module

import HigherToposTheory.Chapter6.ArbitrarySiteFlatFunctors
import HigherToposTheory.Chapter6.InitialSheaves
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter7.HeytingVanishing
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# Examples for HTT Remark 6.2.3.21 (`HigherToposTheory.Chapter6.ArbitrarySiteFlatFunctors`)

## Part I: ∞-topos arbitrary-site witnesses (no finite limits in `C`)

1. **Non-finite-limit source**: `C := nerve (Discrete Bool)`. We prove
   `not_admitsFiniteColimits_op_nerveDiscreteBool : ¬ AdmitsFiniteColimits C.op`, so HTT
   Proposition 6.2.3.20 does not apply to `C`.
2. **Non-trivial empty-cover site**: `erasedFalseTopology : InfinityGrothendieckTopology C`,
   in which every sieve (including `⊥`) covers `false` while only `⊤` covers `true`.
   We verify `erasedFalseTopology ≠ trivialInfinityGrothendieckTopology C`.
3. **Positive arbitrary-site witness**: For a chosen sheafification
   `L : P(C) → Shv_{erasedFalse}(C)`, we apply
   `sheafYonedaRestriction_universalProperty_arbitrarySite` and
   `isFlatOnRepresentableCones_and_coveringCondition_yoneda_comp` to `L ∘ j` (and
   `mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff` in item 4).
4. **Negative empty-cover discriminator**: For `X = P(C)` (an ∞-topos), the Yoneda
   embedding `j : C → P(C)` satisfies `IsFlatOnRepresentableCones j` (via `𝟙 P(C)`) and lies
   in the essential image of `leftExactYonedaRestriction C P(C)`, yet FAILS
   `CoveringCondition erasedFalseTopology j` and does NOT lie in the essential image of
   `sheafYonedaRestriction L P(C)`.

## Part II: Ordinary arbitrary-source flatness iff and Yoneda LKE controls

Adapted and extended from `@Yonoha` (Keima Akasaka)'s controls on Hub `#4088`
(`#issuecomment-8030287995`, `#issuecomment-8037420335`, `#issuecomment-8042813063`):

1. **Discrete `Bool` negative control**: `F0 : Discrete Bool ⥤ Type` constant at `PUnit`
   (no terminal object in `Discrete Bool`). We verify `lan_readLabel` (reading back `false`
   and `true` through `LeftExtension.coconeAt`), `not_subsingleton_terminal_discreteBool`, and
   `not_preservesFiniteLimits_discreteBool : ¬ PreservesFiniteLimits (Ordinary.weight F0)` via
   `Ordinary.preservesFiniteLimits_weight_iff`.
2. **Moving 3-object poset positive control**: `ThreeSpan` (`0 → 1`, `0 → 2`, no arrow between
   `1` and `2`, non-invertible arrows, no terminal object). For `FSpan : ThreeSpan ⥤ Type`
   constant at `PUnit`, `FSpan.Elements` is cofiltered (initial object `0`), hence
   `PreservesFiniteLimits (Ordinary.weight FSpan)` by `Ordinary.preservesFiniteLimits_weight_iff`,
   and we check `Ordinary.weightLimitIso_leg` on moving presheaves `PSpan` and `QSpan`.
3. **Groupoid `B C₂` positive vs negative control**: `SingleObj (Multiplicative (ZMod 2))`
   has no terminal object. The regular `C₂`-action `FReg` has cofiltered `Elements` and
   satisfies `PreservesFiniteLimits (Ordinary.weight FReg)`, whereas the trivial singleton
   action `FTriv` fails `IsCofiltered FTriv.Elements` and fails
   `PreservesFiniteLimits (Ordinary.weight FTriv)`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.PresheafAmbient
open HigherToposTheory.SiteSheafUniversalProperty
open HigherToposTheory.ArbitrarySiteFlatFunctors
open scoped Simplicial

namespace HigherToposTheory.Examples.ArbitrarySiteFlatFunctors

/-! ## Part I: ∞-topos arbitrary-site witnesses on `nerve (Discrete Bool)` -/

section HigherSite

noncomputable section

/-- The disconnected 2-object ∞-category `C = nerve (Discrete Bool)`. -/
private abbrev C : SSet.{0} := nerve (Discrete Bool)

/-- The vertex `false` of `nerve (Discrete Bool)`. -/
private abbrev vFalse : C _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk false)

/-- The vertex `true` of `nerve (Discrete Bool)`. -/
private abbrev vTrue : C _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk true)

/-- Every 1-simplex in `nerve (Discrete Bool)` has equal source and target `Bool` tags. -/
private theorem nerveDiscreteBool_edge_eq (e : C _⦋1⦌) :
    (e.obj 0).as = (e.obj 1).as :=
  Discrete.eq_of_hom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- `nerve (Discrete Bool)` does NOT admit finite limits (it has no final object), so
HTT Proposition 6.2.3.20 does not apply to `C`. -/
theorem not_admitsFiniteColimits_op_nerveDiscreteBool : ¬ AdmitsFiniteColimits C.op := by
  intro hFin
  let : (⊥_ SSet.{0}).Finite := inferInstance
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit C.op).1 hFin
    (⊥_ SSet.{0}) (initial.to C.op)
  let q := (simplicialUndercategoryVertexEquiv (initial.to C.op) c).val
  have hqCol : IsColimitDiagram q := (isInfinityColimit_iff_isColimitDiagram _ _).1 hc
  have hInit : IsInitial C.op (SSet.yonedaEquiv (simplicialRightConePoint.app (⊥_ SSet.{0}) ≫ q)) :=
    (isColimitDiagram_iff_isInitial_of_isInitial initialIsInitial q).1 hqCol
  let tOp := SSet.yonedaEquiv (simplicialRightConePoint.app (⊥_ SSet.{0}) ≫ q)
  obtain ⟨eFop, hF0, hF1⟩ := hInit.exists_hom (opObjEquiv.symm vFalse)
  obtain ⟨eTop, hT0, hT1⟩ := hInit.exists_hom (opObjEquiv.symm vTrue)
  have hF_src : ((C.δ 1 (opObjEquiv eFop)).obj 0).as = false := by
    have := congrArg (fun x : C.op _⦋0⦌ ↦ ((opObjEquiv x).obj 0).as) hF1
    simpa using this
  have hF_tgt : ((C.δ 0 (opObjEquiv eFop)).obj 0).as = ((opObjEquiv tOp).obj 0).as := by
    have := congrArg (fun x : C.op _⦋0⦌ ↦ ((opObjEquiv x).obj 0).as) hF0
    simpa using this
  have hT_src : ((C.δ 1 (opObjEquiv eTop)).obj 0).as = true := by
    have := congrArg (fun x : C.op _⦋0⦌ ↦ ((opObjEquiv x).obj 0).as) hT1
    simpa using this
  have hT_tgt : ((C.δ 0 (opObjEquiv eTop)).obj 0).as = ((opObjEquiv tOp).obj 0).as := by
    have := congrArg (fun x : C.op _⦋0⦌ ↦ ((opObjEquiv x).obj 0).as) hT0
    simpa using this
  have hEdge (e : C _⦋1⦌) : ((C.δ 1 e).obj 0).as = ((C.δ 0 e).obj 0).as :=
    nerveDiscreteBool_edge_eq e
  have hFalseEqTrue : false = true :=
    hF_src.symm.trans ((hEdge (opObjEquiv eFop)).trans
      (hF_tgt.trans (hT_tgt.symm.trans ((hEdge (opObjEquiv eTop)).symm.trans hT_src))))
  exact Bool.false_ne_true hFalseEqTrue

/-- Ordinary Grothendieck topology on `Discrete Bool` in which every sieve (including `⊥`) covers
`false`, while only `⊤` covers `true`. -/
private def erasedFalseOrdTopology : CategoryTheory.GrothendieckTopology (Discrete Bool) where
  sieves X := if X.as = false then Set.univ else { S | S = ⊤ }
  top_mem' X := by
    by_cases h : X.as = false
    · simp [h]
    · simp [h]
  pullback_stable' X Y S f hS := by
    have hEq : Y.as = X.as := Discrete.eq_of_hom f
    by_cases h : X.as = false
    · simp [hEq, h]
    · have hS' : S = ⊤ := by simpa [h] using hS
      subst hS'
      simp [hEq, h]
  transitive' X S hS R hR := by
    by_cases h : X.as = false
    · simp [h]
    · have hS' : S = ⊤ := by simpa [h] using hS
      subst hS'
      have hId := hR (Y := X) (f := 𝟙 X) trivial
      have hId' : Sieve.pullback (𝟙 X) R = ⊤ := by simpa [h] using hId
      have hRtop : R = ⊤ := by simpa [Sieve.pullback_id] using hId'
      simp [h, hRtop]

/-- The corresponding ∞-Grothendieck topology on `nerve (Discrete Bool)`: the empty sieve covers
`false`, while only the maximal sieve covers `true`. -/
private def erasedFalseTopology : InfinityGrothendieckTopology C :=
  (infinityGrothendieckTopologyNerveEquiv (Discrete Bool)).symm erasedFalseOrdTopology

/-- The empty sieve `⊥` covers `vFalse` in `erasedFalseTopology`, distinguishing it from the
trivial topology on `nerve (Discrete Bool)`. -/
theorem bot_mem_erasedFalseTopology_and_ne_trivial :
    (⊥ : ObjectSieve vFalse) ∈ erasedFalseTopology.sieves vFalse ∧
      erasedFalseTopology ≠ trivialInfinityGrothendieckTopology C := by
  have hMem : (⊥ : ObjectSieve vFalse) ∈ erasedFalseTopology.sieves vFalse := by
    have hOrd : (⊥ : Sieve (Discrete.mk false)) ∈ erasedFalseOrdTopology (Discrete.mk false) := by
      change (⊥ : Sieve (Discrete.mk false)) ∈
        (if (Discrete.mk false).as = false then Set.univ else { S | S = ⊤ })
      simp
    have hEmpty := (SiteSheaves.emptyCoverSieve_nerve_iff erasedFalseOrdTopology
      (Discrete.mk false)).2 hOrd
    exact (SiteSheaves.emptyCoverSieve_obj_mk (J := erasedFalseTopology) vFalse).1 hEmpty
  have hNotTriv : (⊥ : ObjectSieve vFalse) ∉ (trivialInfinityGrothendieckTopology C).sieves vFalse := by
    intro h
    let idV : (simplicialOvercategory (SSet.const vFalse : (Δ[0] : SSet.{0}) ⟶ C)) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv (SSet.const vFalse)).symm ⟨SSet.const vFalse, SSet.comp_const _ _⟩
    have hTop : (⊤ : ObjectSieve vFalse).obj (SSet.HomotopyCategory.mk idV) := trivial
    change (⊥ : ObjectSieve vFalse) = ⊤ at h
    rw [← h] at hTop
    exact hTop
  exact ⟨hMem, fun hEq ↦ hNotTriv (hEq ▸ hMem)⟩

/-- A chosen sheafification left adjoint `L : P(C) → Shv_{erasedFalse}(C)`. -/
private def L : PresheafAmbient.presheaves.{0, 1} C ⟶ (sheaves erasedFalseTopology : SSet.{1}) :=
  (exists_isQuasicategoryLeftAdjoint erasedFalseTopology).choose

private theorem hL : IsQuasicategoryLeftAdjoint L (sheaves erasedFalseTopology).ι :=
  (exists_isQuasicategoryLeftAdjoint erasedFalseTopology).choose_spec

/-- **Positive arbitrary-site witness (HTT Remark 6.2.3.21).** On `C = nerve (Discrete Bool)`
(which has NO finite limits) equipped with `erasedFalseTopology`, `sheafYonedaRestriction L _`
is fully faithful and the sheafified Yoneda embedding `L ∘ j` is flat on representable cones,
satisfies `CoveringCondition`, and lies in the essential image of `sheafYonedaRestriction`. -/
theorem arbitrarySite_sheafYoneda_positive :
    SimplicialMap.IsFullyFaithful
        (sheafYonedaRestriction L (sheaves erasedFalseTopology : SSet.{1})) ∧
      IsFlatOnRepresentableCones (PresheafAmbient.yoneda.{0, 1} C ≫ L) ∧
      CoveringCondition erasedFalseTopology (PresheafAmbient.yoneda.{0, 1} C ≫ L) ∧
      (mapHomotopyCategory (sheafYonedaRestriction L (sheaves erasedFalseTopology : SSet.{1}))).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _
          (PresheafAmbient.yoneda.{0, 1} C ≫ L))) := by
  have hUniv := sheafYonedaRestriction_universalProperty_arbitrarySite erasedFalseTopology
    (isInfinityTopos_sheaves erasedFalseTopology) hL
  have hBoth := isFlatOnRepresentableCones_and_coveringCondition_yoneda_comp
    erasedFalseTopology hL
  exact ⟨hUniv.1, hBoth.1, hBoth.2, (hUniv.2 _).2 hBoth⟩

/-- **Flatness of `j : C → P(C)` on the non-finite-limit source `C = nerve (Discrete Bool)`.** -/
theorem yoneda_isFlatOnRepresentableCones_nerveDiscreteBool :
    IsFlatOnRepresentableCones (PresheafAmbient.yoneda.{0, 1} C) :=
  ⟨𝟙 _, fun q hq ↦ (Category.comp_id q).symm ▸ hq,
    by rw [Category.comp_id]; exact AreHomotopic.refl _,
    PreservesRepresentableFiniteLimits.of_isLeftExact (LeftExactInfinityCategories.isLeftExact_id _)⟩

/-- **Negative empty-cover discriminator (HTT Remark 6.2.3.21).** Into the ∞-topos
`X = P(nerve (Discrete Bool))`, the Yoneda embedding `j : C → P(C)` is flat on representable
cones (and lies in the essential image of `leftExactYonedaRestriction`), yet FAILS
`CoveringCondition erasedFalseTopology` and does NOT lie in the essential image of
`sheafYonedaRestriction L P(C)` because the empty sieve covers `false`. -/
theorem yoneda_fails_emptyCover_and_essImage :
    IsFlatOnRepresentableCones (PresheafAmbient.yoneda.{0, 1} C) ∧
      ¬ CoveringCondition erasedFalseTopology (PresheafAmbient.yoneda.{0, 1} C) ∧
      ¬ (mapHomotopyCategory (sheafYonedaRestriction L (PresheafAmbient.presheaves.{0, 1} C))).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{0, 1} C))) := by
  have hFlat := yoneda_isFlatOnRepresentableCones_nerveDiscreteBool
  have hTopX : IsInfinityTopos.{0, 1} (PresheafAmbient.presheaves.{0, 1} C) :=
    InfinityToposIsSemitopos.isInfinityTopos_presheaves C
  have hNotCov : ¬ CoveringCondition erasedFalseTopology (PresheafAmbient.yoneda.{0, 1} C) := by
    intro hCov
    have hCovId : CoveringCondition erasedFalseTopology
        (PresheafAmbient.yoneda.{0, 1} C ≫ 𝟙 (PresheafAmbient.presheaves.{0, 1} C)) := by
      rwa [Category.comp_id]
    have hImg := (SiteSheafUniversalProperty.forall_isEffectiveEpimorphism_iff_coveringCondition
      erasedFalseTopology hTopX (fun q hq ↦ (Category.comp_id q).symm ▸ hq)).2 hCovId
    have hAdjId : IsQuasicategoryLeftAdjoint
        (𝟙 (PresheafAmbient.presheaves.{0, 1} C)) (𝟙 (PresheafAmbient.presheaves.{0, 1} C)) :=
      ProperGeometricMorphisms.isQuasicategoryLeftAdjoint_id_of_isInfinityTopos hTopX
    have hAllSheaves := (SheafPushforwardCriterion.mem_sheavesOnSite_iff_isEffectiveEpimorphism_imageCone
      erasedFalseTopology hTopX hAdjId (LeftExactInfinityCategories.isLeftExact_id _)).2 hImg
    have hBotSheaf : presheaves.ofSieve (⊥ : InfinitySieve C) ∈
        (SiteSheaves.sheavesOnSite erasedFalseTopology).obj (op ⦋0⦌) :=
      hAllSheaves (ULift.up (presheaves.ofSieve (⊥ : InfinitySieve C)))
    have hBotLocal := (SiteSheaves.mem_sheavesOnSite_iff erasedFalseTopology _).1 hBotSheaf
    have hContr : IsWeaklyContractible
        (presheaves.kanValue (presheaves.ofSieve (⊥ : InfinitySieve C)) vFalse).obj :=
      SiteSheaves.isWeaklyContractible_kanValue_of_isLocal
        (fun c hc ↦ by
          obtain ⟨w, hwMono, hwSieve⟩ := SiteSheaves.exists_correspondsToSieve_bot c
          exact ⟨w, ⟨hwMono, c, ⊥, hc, hwSieve⟩, hwSieve⟩)
        hBotLocal bot_mem_erasedFalseTopology_and_ne_trivial.1
    let : (presheaves.kanValue (presheaves.ofSieve (⊥ : InfinitySieve C)) vFalse).obj.KanComplex :=
      (presheaves.kanValue (presheaves.ofSieve (⊥ : InfinitySieve C)) vFalse).property
    have hNonempty : Nonempty
        ((presheaves.kanValue (presheaves.ofSieve (⊥ : InfinitySieve C)) vFalse).obj _⦋0⦌) :=
      nonempty_obj0_of_isWeaklyContractible hContr
    exact InfinitySieve.bot_obj _ (SiteSheaves.nonempty_kanValue_ofSieve_iff.1 hNonempty)
  have hNotEss : ¬ (mapHomotopyCategory (sheafYonedaRestriction L
      (PresheafAmbient.presheaves.{0, 1} C))).essImage
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{0, 1} C))) :=
    fun hEss ↦ hNotCov ((mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff
      erasedFalseTopology hTopX hL _).1 hEss).2
  exact ⟨hFlat, hNotCov, hNotEss⟩

end

end HigherSite

/-! ## Part II: Ordinary arbitrary-source flatness iff and Yoneda LKE controls -/

section OrdinaryControls

open HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary

/-! ### 1. Discrete `Bool` negative control (adapted from `@Yonoha` `#4088#issuecomment-8030287995`, `#8042813063`) -/

section DiscreteBoolControl

private abbrev D := Discrete Bool
private abbrev F0 : D ⥤ Type := (Functor.const D).obj PUnit
private abbrev P0 : Dᵒᵖ ⥤ Type := (Functor.const Dᵒᵖ).obj PUnit

private def elt (b : Bool) : F0.Elements := F0.elementsMk (Discrete.mk b) PUnit.unit

private def labelCocone : Cocone (diagram F0 P0) :=
  { pt := Bool
    ι :=
      { app e := ↾fun _ => e.unop.obj.as
        naturality i j f := by
          ext x
          change j.unop.obj.as = i.unop.obj.as
          exact Discrete.eq_of_hom f.unop.hom } }

private noncomputable def readLabel : (weight F0).obj P0 ⟶ Bool :=
  colimit.desc (diagram F0 P0) labelCocone

theorem readLabel_ι (b : Bool) :
    readLabel (colimit.ι (diagram F0 P0) (op (elt b)) PUnit.unit) = b :=
  ConcreteCategory.congr_hom (colimit.ι_desc labelCocone (op (elt b))) PUnit.unit

/-- Moving readback through `LeftExtension.coconeAt` on `Discrete Bool`. -/
theorem lan_readLabel (b : Bool) :
    readLabel (((Functor.LeftExtension.mk (weight F0) (repNatIso F0).inv).coconeAt P0).ι.app
      (CostructuredArrow.mk ((yonedaEquiv (X := Discrete.mk b) (F := P0)).symm PUnit.unit))
      PUnit.unit) = b := by
  rw [weightCoconeAt_leg]
  exact readLabel_ι b

/-- The weighted colimit of the terminal presheaf `P0` is not a subsingleton. -/
theorem not_subsingleton_terminal_discreteBool : ¬ Subsingleton ((weight F0).obj P0) := by
  intro h
  have H := congrArg readLabel (h.allEq
    (colimit.ι (diagram F0 P0) (op (elt false)) PUnit.unit)
    (colimit.ι (diagram F0 P0) (op (elt true)) PUnit.unit))
  rw [readLabel_ι, readLabel_ι] at H
  contradiction

/-- `Discrete Bool` has no common target for `false` and `true` (no terminal object). -/
theorem no_common_target_discreteBool (c : D) (f : Discrete.mk false ⟶ c)
    (g : Discrete.mk true ⟶ c) : False := by
  have h : false = true := (Discrete.eq_of_hom f).trans (Discrete.eq_of_hom g).symm
  contradiction

/-- `weight F0` does not preserve finite limits (applied via `preservesFiniteLimits_weight_iff`). -/
theorem not_preservesFiniteLimits_discreteBool : ¬ PreservesFiniteLimits (weight F0) := by
  intro hPres
  have hCof : IsCofiltered F0.Elements := (preservesFiniteLimits_weight_iff F0).1 hPres
  obtain ⟨w, f, g, _⟩ := @IsCofilteredOrEmpty.cone_objs _ _ hCof.toIsCofilteredOrEmpty
    (elt false) (elt true)
  have h1 : w.obj.as = false := Discrete.eq_of_hom f.hom
  have h2 : w.obj.as = true := Discrete.eq_of_hom g.hom
  exact Bool.false_ne_true (h1.symm.trans h2)

end DiscreteBoolControl

/-! ### 2. Moving 3-object poset positive control (`0 → 1`, `0 → 2`, no terminal object; `#4088#issuecomment-8037420335`) -/

section ThreeSpanControl

/-- Three-object poset with non-invertible arrows `base → left`, `base → right` and no arrow
between `left` and `right`. -/
private inductive ThreeSpan
  | base
  | left
  | right
  deriving DecidableEq

private def ThreeSpan.le (a b : ThreeSpan) : Prop :=
  match a, b with
  | .base, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

private instance : PartialOrder ThreeSpan where
  le := ThreeSpan.le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [ThreeSpan.le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [ThreeSpan.le]

/-- `ThreeSpan` has no terminal object (no common upper bound of `left` and `right`). -/
theorem no_terminal_threeSpan (t : ThreeSpan) (h1 : ThreeSpan.left ⟶ t)
    (h2 : ThreeSpan.right ⟶ t) : False := by
  cases t
  · exact h1.down.down
  · exact h2.down.down
  · exact h1.down.down

private abbrev FSpan : ThreeSpan ⥤ Type := (Functor.const ThreeSpan).obj PUnit

private instance : IsCofiltered FSpan.Elements where
  nonempty := ⟨FSpan.elementsMk ThreeSpan.base PUnit.unit⟩
  cone_objs e₁ e₂ :=
    ⟨FSpan.elementsMk ThreeSpan.base PUnit.unit,
      ⟨homOfLE (by cases e₁.obj <;> trivial), rfl⟩,
      ⟨homOfLE (by cases e₂.obj <;> trivial), rfl⟩, trivial⟩
  cone_maps e₁ e₂ f g :=
    ⟨e₁, 𝟙 e₁, Functor.Elements.hom_ext (Subsingleton.elim _ _)⟩

/-- `weight FSpan` preserves finite limits even though `ThreeSpan` has no terminal object. -/
theorem preservesFiniteLimits_threeSpan : PreservesFiniteLimits (weight FSpan) :=
  (preservesFiniteLimits_weight_iff FSpan).2 inferInstance

/-- Moving presheaf `P`: `P(base) = Fin 3`, `P(left) = Bool`, `P(right) = PUnit`. -/
private def PSpan : PSh (C := ThreeSpan) where
  obj x := match x.unop with
    | .base => Fin 3
    | .left => Bool
    | .right => PUnit
  map {x y} f := match x, y with
    | op .base, op .base => ↾id
    | op .left, op .base => ↾fun b => if b then (1 : Fin 3) else 0
    | op .right, op .base => ↾fun _ => (2 : Fin 3)
    | op .left, op .left => ↾id
    | op .right, op .right => ↾id
    | op .base, op .left => False.elim f.unop.down.down
    | op .base, op .right => False.elim f.unop.down.down
    | op .left, op .right => False.elim f.unop.down.down
    | op .right, op .left => False.elim f.unop.down.down
  map_id x := by cases x with | op a => cases a <;> rfl
  map_comp {x y z} f g := by
    cases x with | op a => cases y with | op b => cases z with | op c =>
      cases a <;> cases b <;> cases c <;> first
        | rfl
        | exact False.elim f.unop.down.down
        | exact False.elim g.unop.down.down

/-- Moving presheaf `Q`: `Q(base) = Bool`, `Q(left) = PUnit`, `Q(right) = Bool`. -/
private def QSpan : PSh (C := ThreeSpan) where
  obj x := match x.unop with
    | .base => Bool
    | .left => PUnit
    | .right => Bool
  map {x y} f := match x, y with
    | op .base, op .base => ↾id
    | op .left, op .base => ↾fun _ => false
    | op .right, op .base => ↾id
    | op .left, op .left => ↾id
    | op .right, op .right => ↾id
    | op .base, op .left => False.elim f.unop.down.down
    | op .base, op .right => False.elim f.unop.down.down
    | op .left, op .right => False.elim f.unop.down.down
    | op .right, op .left => False.elim f.unop.down.down
  map_id x := by cases x with | op a => cases a <;> rfl
  map_comp {x y z} f g := by
    cases x with | op a => cases y with | op b => cases z with | op c =>
      cases a <;> cases b <;> cases c <;> first
        | rfl
        | exact False.elim f.unop.down.down
        | exact False.elim g.unop.down.down

/-- Canonical `weightLimitIso_leg` check on the moving binary pair `(PSpan, QSpan)` over
`ThreeSpan`. -/
theorem threeSpan_weightLimitIso_leg_check
    (j : Discrete WalkingPair)
    (i : FSpan.Elementsᵒᵖ)
    (x : (limit (pair PSpan QSpan)).obj (op i.unop.obj)) :
    limit.π (pair PSpan QSpan ⋙ weight FSpan) j
        ((weightLimitIso FSpan (pair PSpan QSpan)).hom
          (colimit.ι (diagram FSpan (limit (pair PSpan QSpan))) i x)) =
      colimit.ι (diagram FSpan ((pair PSpan QSpan).obj j)) i
        ((limit.π (pair PSpan QSpan) j).app (op i.unop.obj) x) :=
  weightLimitIso_leg FSpan (pair PSpan QSpan) j i x

end ThreeSpanControl

/-! ### 3. Groupoid `B C₂` positive (regular action) vs negative (trivial action) control -/

section BC2Control

private abbrev BC2 : Type := SingleObj (Multiplicative (ZMod 2))

/-- `B C₂` has no terminal object (its sole object has two distinct endomorphisms `0 ≠ 1`). -/
theorem no_terminal_BC2 :
    ∃ (f g : (SingleObj.star (Multiplicative (ZMod 2)) : BC2) ⟶ SingleObj.star _), f ≠ g := by
  refine ⟨Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
  intro h
  have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h
  exact (by decide : (0 : ZMod 2) ≠ 1) h01

/-- Regular `C₂`-action on `ZMod 2` by translation. -/
private def FReg : BC2 ⥤ Type where
  obj _ := ZMod 2
  map g := ↾fun x => Multiplicative.toAdd g + x
  map_id _ := by ext x; change (0 : ZMod 2) + x = x; simp
  map_comp {X Y Z} f g := by
    let f' : Multiplicative (ZMod 2) := f
    let g' : Multiplicative (ZMod 2) := g
    ext x
    change Multiplicative.toAdd (g' * f') + x =
      Multiplicative.toAdd g' + (Multiplicative.toAdd f' + x)
    rw [toAdd_mul, add_assoc]

/-- Trivial `C₂`-action on `PUnit`. -/
private def FTriv : BC2 ⥤ Type := (Functor.const BC2).obj PUnit

private instance : IsCofiltered FReg.Elements where
  nonempty := ⟨FReg.elementsMk (SingleObj.star _) (0 : ZMod 2)⟩
  cone_objs e₁ e₂ := by
    let v₁ : ZMod 2 := e₁.val
    let v₂ : ZMod 2 := e₂.val
    exact ⟨FReg.elementsMk (SingleObj.star _) (0 : ZMod 2),
      ⟨Multiplicative.ofAdd v₁, by change v₁ + (0 : ZMod 2) = v₁; simp⟩,
      ⟨Multiplicative.ofAdd v₂, by change v₂ + (0 : ZMod 2) = v₂; simp⟩, trivial⟩
  cone_maps e₁ e₂ f g := by
    refine ⟨e₁, 𝟙 e₁, Functor.Elements.hom_ext ?_⟩
    let v₁ : ZMod 2 := e₁.val
    let v₂ : ZMod 2 := e₂.val
    let f' : Multiplicative (ZMod 2) := f.hom
    let g' : Multiplicative (ZMod 2) := g.hom
    have hf : Multiplicative.toAdd f' + v₁ = v₂ := f.map_val
    have hg : Multiplicative.toAdd g' + v₁ = v₂ := g.map_val
    have hEq : Multiplicative.toAdd f' = Multiplicative.toAdd g' :=
      add_right_cancel (hf.trans hg.symm)
    have hHom : f' = g' := Multiplicative.toAdd.injective hEq
    change f' * (1 : Multiplicative (ZMod 2)) = g' * (1 : Multiplicative (ZMod 2))
    rw [hHom]

/-- Positive groupoid witness: the regular `C₂`-action is flat (`PreservesFiniteLimits`). -/
theorem preservesFiniteLimits_BC2_regular : PreservesFiniteLimits (weight FReg) :=
  (preservesFiniteLimits_weight_iff FReg).2 inferInstance

/-- Negative groupoid witness: the trivial singleton `C₂`-action is NOT flat because its
category of elements has two parallel automorphisms `0 ≠ 1` with no equalizer. -/
theorem not_preservesFiniteLimits_BC2_trivial : ¬ PreservesFiniteLimits (weight FTriv) := by
  intro hPres
  have hCof : IsCofiltered FTriv.Elements := (preservesFiniteLimits_weight_iff FTriv).1 hPres
  let e : FTriv.Elements := FTriv.elementsMk (SingleObj.star _) PUnit.unit
  let f : e ⟶ e := ⟨Multiplicative.ofAdd (0 : ZMod 2), rfl⟩
  let g : e ⟶ e := ⟨Multiplicative.ofAdd (1 : ZMod 2), rfl⟩
  obtain ⟨w, h, hEq⟩ := @IsCofilteredOrEmpty.cone_maps _ _ hCof.toIsCofilteredOrEmpty e e f g
  let h' : Multiplicative (ZMod 2) := h.hom
  have hMul : Multiplicative.ofAdd (0 : ZMod 2) * h' =
      Multiplicative.ofAdd (1 : ZMod 2) * h' := congrArg Functor.Elements.Hom.hom hEq
  have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective (mul_right_cancel hMul)
  exact (by decide : (0 : ZMod 2) ≠ 1) h01

end BC2Control

end OrdinaryControls

end HigherToposTheory.Examples.ArbitrarySiteFlatFunctors

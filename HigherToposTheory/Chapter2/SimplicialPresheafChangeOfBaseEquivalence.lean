module

public import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison

import all HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
import all HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
import all HigherToposTheory.Chapter1.EnrichedDiagramFree
import all HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomCofibrations
import all HigherToposTheory.Chapter3.EnrichedModel.AllWeakModel
import HigherToposTheory.Chapter1.SimplicialCategoryProducts
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Change-of-base Quillen equivalence for simplicial presheaves

This module formalizes the simplicial case of
[HTT Proposition A.3.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=890)
(April 9, 2017, printed p. 872): if `i : B ⟶ D` is an equivalence of small simplicial
categories (`SimplicialFunctor.IsGeometricEquivalence i`), then enriched left Kan
extension and restriction
`SimplicialPresheafDiagram.extendAdjunction i : extend i ⊣ restrict i`
form a Quillen equivalence for the projective Kan–Quillen model structures.

The proof follows HTT Proposition A.3.3.8 directly:
1. Essential surjectivity of `i` on `ComponentCategory` implies that `restrict i`
   reflects (and preserves) projective weak equivalences.
2. When `i` is homwise monomorphic (`∀ x y, Mono (i.map x y)`), the unit
   `F ⟶ (restrict i).obj ((extend i).obj F)` is a projective weak equivalence for every
   projectively cofibrant `F`, shown by realizing the pushout-unit condition as a left
   lifting property class against pullback-corner maps and verifying it on free boundary
   generators via the Cartesian Kan–Quillen pushout-product axiom (HTT A.3.1.4).
3. For an arbitrary equivalence `i : B ⟶ D` with `Nonempty B`, factor `B ⟶ point SSet`
   into a weak saturation of `sourceCofibrationGenerators` (homwise mono by HTT A.3.2.5)
   followed by a homwise trivial Kan fibration `E ⟶ point SSet`, and factor `i` through
   `SimplicialCategoryProduct.obj D E`, using composition and left cancellation of
   `IsQuillenAdjunction.WeakEquivalenceCriterion`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd toUnit toUnit_unique)
open Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen SimplicialSelfEnrichment

universe u v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherToposTheory

noncomputable section

/-! ## Composition, left cancellation, and natural-iso transport for Quillen equivalences -/

section QuillenEquivalenceAlgebra

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [ModelCategory C] [ModelCategory D] [ModelCategory E]

/-- Composition of two Quillen adjunctions is a Quillen adjunction. -/
theorem IsQuillenAdjunction.comp {F₁ : C ⥤ D} {G₁ : D ⥤ C} {adj₁ : F₁ ⊣ G₁}
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} {adj₂ : F₂ ⊣ G₂}
    (q₁ : IsQuillenAdjunction adj₁) (q₂ : IsQuillenAdjunction adj₂) :
    IsQuillenAdjunction (adj₁.comp adj₂) where
  map_cofibration _ _ f hf := q₂.map_cofibration _ (q₁.map_cofibration f hf)
  map_trivialCofibration _ _ f hf := q₂.map_trivialCofibration _ (q₁.map_trivialCofibration f hf)

private theorem isCofibrant_map_left {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (q : IsQuillenAdjunction adj) (X : C) [IsCofibrant X] : IsCofibrant (F.obj X) := by
  let : PreservesColimit (Functor.empty.{0} C) F :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  have hI : IsInitial (F.obj (⊥_ C)) := initialIsInitial.isInitialObj F _
  have hcof : Cofibration (F.map (initial.to X)) :=
    (cofibration_iff _).2
      (q.map_cofibration _ ((cofibration_iff _).1 (inferInstance : Cofibration (initial.to X))))
  rw [isCofibrant_iff_of_isInitial (F.map (initial.to X)) hI]
  exact hcof

private theorem isFibrant_map_right {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (q : IsQuillenAdjunction adj) (Y : D) [IsFibrant Y] : IsFibrant (G.obj Y) := by
  let : PreservesLimit (Functor.empty.{0} D) G :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape.preservesLimit
  have hT : IsTerminal (G.obj (⊤_ D)) := terminalIsTerminal.isTerminalObj G _
  have hfib : Fibration (G.map (terminal.from Y)) := by
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro A B i hi
    have hY : (trivialCofibrations D).rlp (terminal.from Y) := by
      rw [trivialCofibrations_rlp]
      exact (fibration_iff _).1 (inferInstance : Fibration (terminal.from Y))
    exact (adj.hasLiftingProperty_iff i (terminal.from Y)).1
      (hY _ (q.map_trivialCofibration i hi))
  rw [isFibrant_iff_of_isTerminal (G.map (terminal.from Y)) hT]
  exact hfib

/-- Composition of Quillen equivalences satisfies the weak-equivalence criterion. -/
theorem IsQuillenAdjunction.weakEquivalenceCriterion_comp
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {adj₁ : F₁ ⊣ G₁}
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} {adj₂ : F₂ ⊣ G₂}
    (q₁ : IsQuillenAdjunction adj₁) (q₂ : IsQuillenAdjunction adj₂)
    (h₁ : q₁.WeakEquivalenceCriterion) (h₂ : q₂.WeakEquivalenceCriterion) :
    (q₁.comp q₂).WeakEquivalenceCriterion := by
  intro X Z _ _ f
  let : IsCofibrant (F₁.obj X) := isCofibrant_map_left q₁ X
  let : IsFibrant (G₂.obj Z) := isFibrant_map_right q₂ Z
  have hsymm : ((adj₁.comp adj₂).homEquiv X Z).symm f =
      (adj₂.homEquiv (F₁.obj X) Z).symm ((adj₁.homEquiv X (G₂.obj Z)).symm f) := by
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
  rw [hsymm]
  exact (h₁ X (G₂.obj Z) f).trans (h₂ (F₁.obj X) Z ((adj₁.homEquiv X (G₂.obj Z)).symm f))

/-- Left cancellation (2-out-of-3) for Quillen equivalences via the weak-equivalence
criterion: if `q₁` and `q₁.comp q₂` are Quillen equivalences, then `q₂` is a Quillen
equivalence. -/
theorem IsQuillenAdjunction.weakEquivalenceCriterion_of_comp_left
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {adj₁ : F₁ ⊣ G₁}
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} {adj₂ : F₂ ⊣ G₂}
    (q₁ : IsQuillenAdjunction adj₁) (q₂ : IsQuillenAdjunction adj₂)
    (h₁ : q₁.WeakEquivalenceCriterion) (h₁₂ : (q₁.comp q₂).WeakEquivalenceCriterion) :
    q₂.WeakEquivalenceCriterion := by
  intro Y Z _ _ f
  let : IsFibrant (G₂.obj Z) := isFibrant_map_right q₂ Z
  let j := FibrantObject.HoCat.iResolutionObj Y
  let Y' := FibrantObject.HoCat.resolutionObj Y
  let : IsCofibrant Y' := isCofibrant_of_cofibration j
  have hj_tc : trivialCofibrations D j := (mem_trivialCofibrations_iff j).2 ⟨inferInstance, inferInstance⟩
  have hF₂j : WeakEquivalence (F₂.map j) :=
    ((mem_trivialCofibrations_iff _).1 (q₂.map_trivialCofibration j hj_tc)).2
  let sq : CommSq f j (terminal.from (G₂.obj Z)) (terminal.from Y') :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let f' : Y' ⟶ G₂.obj Z := sq.lift
  have hfj : j ≫ f' = f := sq.fac_left
  let p := CofibrantObject.HoCat.pResolutionObj (G₁.obj Y')
  let X := CofibrantObject.HoCat.resolutionObj (G₁.obj Y')
  let p' : F₁.obj X ⟶ Y' := (adj₁.homEquiv X Y').symm p
  have hp' : WeakEquivalence p' := (h₁ X Y' p).1 inferInstance
  let : IsCofibrant (F₁.obj X) := isCofibrant_map_left q₁ X
  have hF₂p' : WeakEquivalence (F₂.map p') := by
    have : IsIso ((MorphismProperty.Q (weakEquivalences E)).map (F₂.map p')) := by
      have hloc : ((MorphismProperty.Q (weakEquivalences D) ⋙ q₂.leftDerived).map p') ≫
          q₂.leftComparison.app Y' =
          q₂.leftComparison.app (F₁.obj X) ≫
            (MorphismProperty.Q (weakEquivalences E)).map (F₂.map p') :=
        q₂.leftComparison.naturality p'
      have h1 : IsIso ((MorphismProperty.Q (weakEquivalences D)).map p') :=
        Localization.inverts _ (weakEquivalences D) p' (mem_weakEquivalences p')
      have h2 : IsIso ((MorphismProperty.Q (weakEquivalences D) ⋙ q₂.leftDerived).map p') :=
        q₂.leftDerived.map_isIso _
      exact (isIso_comp_left_iff (q₂.leftComparison.app (F₁.obj X)) _).1
        (by rw [← hloc]; infer_instance)
    exact (weakEquivalence_iff_localization_isIso (F₂.map p')).2 this
  have hcomp_adj : ((adj₁.comp adj₂).homEquiv X Z).symm (adj₁.homEquiv X (G₂.obj Z) (p' ≫ f')) =
      F₂.map p' ≫ (adj₂.homEquiv Y' Z).symm f' := by
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      adj₂.homEquiv_naturality_left_symm]
  have hstep1 : WeakEquivalence f ↔ WeakEquivalence f' := by
    rw [← hfj]
    exact weakEquivalence_precomp_iff j f'
  have hstep2 : WeakEquivalence f' ↔ WeakEquivalence (p' ≫ f') :=
    (weakEquivalence_precomp_iff p' f').symm
  have hstep3 : WeakEquivalence (p' ≫ f') ↔
      WeakEquivalence (adj₁.homEquiv X (G₂.obj Z) (p' ≫ f')) := by
    have h := h₁ X (G₂.obj Z) (adj₁.homEquiv X (G₂.obj Z) (p' ≫ f'))
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hstep4 : WeakEquivalence (adj₁.homEquiv X (G₂.obj Z) (p' ≫ f')) ↔
      WeakEquivalence (F₂.map p' ≫ (adj₂.homEquiv Y' Z).symm f') := by
    rw [← hcomp_adj]
    exact h₁₂ X Z _
  have hstep5 : WeakEquivalence (F₂.map p' ≫ (adj₂.homEquiv Y' Z).symm f') ↔
      WeakEquivalence ((adj₂.homEquiv Y' Z).symm f') :=
    weakEquivalence_precomp_iff (F₂.map p') _
  have hstep6 : WeakEquivalence ((adj₂.homEquiv Y' Z).symm f') ↔
      WeakEquivalence ((adj₂.homEquiv Y Z).symm f) := by
    rw [← hfj, adj₂.homEquiv_naturality_left_symm]
    exact (weakEquivalence_precomp_iff (F₂.map j) _).symm
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans hstep6))))

/-- Transporting `WeakEquivalenceCriterion` between two Quillen adjunctions whose right
adjoints are naturally isomorphic. -/
theorem IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight
    {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C} {adj₁ : F₁ ⊣ G₁} {adj₂ : F₂ ⊣ G₂}
    (q₁ : IsQuillenAdjunction adj₁) (q₂ : IsQuillenAdjunction adj₂)
    (eR : G₁ ≅ G₂) :
    q₁.WeakEquivalenceCriterion ↔ q₂.WeakEquivalenceCriterion := by
  let adj₁' : F₁ ⊣ G₂ := adj₁.ofNatIsoRight eR
  let eL : F₁ ≅ F₂ := Adjunction.leftAdjointUniq adj₁' adj₂
  have hrel : ∀ (X : C) (Y : D) (f : X ⟶ G₂.obj Y),
      (adj₂.homEquiv X Y).symm f = eL.inv.app X ≫ (adj₁.homEquiv X Y).symm (f ≫ eR.inv.app Y) := by
    intro X Y f
    apply (adj₂.homEquiv X Y).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    have hunit : adj₂.unit.app X ≫ G₂.map (eL.inv.app X) = adj₁'.unit.app X :=
      Adjunction.unit_leftAdjointUniq_hom_app adj₂ adj₁' X
    rw [hunit, ← Adjunction.homEquiv_unit]
    symm
    change adj₁'.homEquiv X Y ((adj₁.homEquiv X Y).symm (f ≫ eR.inv.app Y)) = f
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Equiv.apply_symm_apply, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  constructor
  · intro h₁ X Y _ _ f
    rw [hrel X Y f, weakEquivalence_precomp_iff (eL.inv.app X)]
    exact (weakEquivalence_postcomp_iff f (eR.inv.app Y)).symm.trans (h₁ X Y (f ≫ eR.inv.app Y))
  · intro h₂ X Y _ _ f
    have hf := h₂ X Y (f ≫ eR.hom.app Y)
    rw [hrel X Y (f ≫ eR.hom.app Y), Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
      weakEquivalence_precomp_iff (eL.inv.app X)] at hf
    exact (weakEquivalence_postcomp_iff f (eR.hom.app Y)).symm.trans hf

end QuillenEquivalenceAlgebra

/-! ## Step A: Essential surjectivity implies `restrict i` reflects projective weak equivalences -/

namespace SimplicialPresheafDiagram

private theorem simplicialGeometricWeakEquivalences_iff_isIso_L {X Y : SSet.{u}} (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences f ↔ IsIso (toSimplicialGeometricHomotopyCategory.map f) := by
  let := kanQuillenModelCategory.{u}
  exact (weakEquivalence_iff f).symm.trans (weakEquivalence_iff_localization_isIso f)

section Reflection

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory

variable {D : SmallSimplicialCategory.{u}}

private def homotopyAction (F : SimplicialPresheafDiagram D) {x y : D}
    (u : (of.{u} x : ComponentCategory.{u} D) ⟶ of.{u} y) :
    (L).obj (F.presheaf.value y) ⟶ (L).obj (F.presheaf.value x) :=
  (λ_ ((L).obj (F.presheaf.value y))).inv ≫
    (SimplicialFunctor.geometricHomEquiv x y u ▷ (L).obj (F.presheaf.value y)) ≫
    μ L (x ⟶[SSet.{u}] y) (F.presheaf.value y) ≫ (L).map (F.presheaf.action x y)

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyAction_id (F : SimplicialPresheafDiagram D) (x : D) :
    homotopyAction F (𝟙 (of.{u} x)) = 𝟙 ((L).obj (F.presheaf.value x)) := by
  unfold homotopyAction
  rw [SimplicialFunctor.geometricHomEquiv_id]
  change (λ_ _).inv ≫ ((ε L ≫ (L).map (eId SSet.{u} x)) ▷ _) ≫
    μ L _ _ ≫ (L).map (F.presheaf.action x x) = 𝟙 _
  rw [MonoidalCategory.comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.map_comp]
  have hlu := Functor.LaxMonoidal.left_unitality_inv L (F.presheaf.value x)
  rw [reassoc_of% hlu, ← Functor.map_comp]
  have hid : (λ_ (F.presheaf.value x)).inv ≫ (eId SSet.{u} x ▷ F.presheaf.value x) ≫
      F.presheaf.action x x = 𝟙 (F.presheaf.value x) := F.presheaf.action_id x
  rw [hid, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyAction_comp (F : SimplicialPresheafDiagram D) {x y z : D}
    (u : (of.{u} x : ComponentCategory.{u} D) ⟶ of.{u} y)
    (v : (of.{u} y : ComponentCategory.{u} D) ⟶ of.{u} z) :
    homotopyAction F (u ≫ v) = homotopyAction F v ≫ homotopyAction F u := by
  unfold homotopyAction
  rw [SimplicialFunctor.geometricHomEquiv_comp]
  let g₁ := SimplicialFunctor.geometricHomEquiv x y u
  let g₂ := SimplicialFunctor.geometricHomEquiv y z v
  let A := x ⟶[SSet.{u}] y
  let B' := y ⟶[SSet.{u}] z
  let C' := x ⟶[SSet.{u}] z
  let V := F.presheaf.value z
  let W := F.presheaf.value y
  simp only [Category.assoc]
  change (λ_ ((L).obj V)).inv ≫
    (((λ_ (𝟙_ H)).inv ≫ (g₁ ⊗ₘ g₂) ≫ μ L A B' ≫ (L).map (eComp SSet.{u} x y z)) ▷ (L).obj V) ≫
    μ L C' V ≫ (L).map (F.presheaf.action x z) =
    (λ_ ((L).obj V)).inv ≫ (g₂ ▷ (L).obj V) ≫ μ L B' V ≫ (L).map (F.presheaf.action y z) ≫
      (λ_ ((L).obj W)).inv ≫ (g₁ ▷ (L).obj W) ≫ μ L A W ≫ (L).map (F.presheaf.action x y)
  have hcomp : eComp SSet.{u} x y z ▷ V ≫ F.presheaf.action x z =
      (α_ A B' V).hom ≫ (A ◁ F.presheaf.action y z) ≫ F.presheaf.action x y :=
    (Iso.inv_comp_eq _).1 (F.presheaf.action_comp x y z)
  rw [MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc,
    MonoidalCategory.comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.map_comp, hcomp, Functor.map_comp, Functor.map_comp,
    Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]
  have hnat : (L).map (F.presheaf.action y z) ≫ (λ_ ((L).obj W)).inv ≫ (g₁ ▷ (L).obj W) ≫ μ L A W =
      (λ_ ((L).obj (B' ⊗ V))).inv ≫ (g₁ ▷ (L).obj (B' ⊗ V)) ≫ μ L A (B' ⊗ V) ≫
        (L).map (A ◁ F.presheaf.action y z) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← Functor.LaxMonoidal.μ_natural_right]
  rw [reassoc_of% hnat]
  have hnat2 : μ L B' V ≫ (λ_ ((L).obj (B' ⊗ V))).inv ≫ (g₁ ▷ (L).obj (B' ⊗ V)) ≫
      μ L A (B' ⊗ V) =
      (λ_ ((L).obj B' ⊗ (L).obj V)).inv ≫ (g₁ ▷ ((L).obj B' ⊗ (L).obj V)) ≫
        ((L).obj A ◁ μ L B' V) ≫ μ L A (B' ⊗ V) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  rw [reassoc_of% hnat2]
  have hnat3 : (g₂ ▷ (L).obj V) ≫ (λ_ ((L).obj B' ⊗ (L).obj V)).inv ≫
      (g₁ ▷ ((L).obj B' ⊗ (L).obj V)) =
      (λ_ (𝟙_ H ⊗ (L).obj V)).inv ≫ (g₁ ▷ (𝟙_ H ⊗ (L).obj V)) ≫
        ((L).obj A ◁ (g₂ ▷ (L).obj V)) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  rw [reassoc_of% hnat3]
  have hmon : (λ_ ((L).obj V)).inv ≫ (λ_ (𝟙_ H)).inv ▷ (L).obj V ≫ (g₁ ⊗ₘ g₂) ▷ (L).obj V ≫
      (α_ ((L).obj A) ((L).obj B') ((L).obj V)).hom =
      (λ_ ((L).obj V)).inv ≫ (λ_ (𝟙_ H ⊗ (L).obj V)).inv ≫
        g₁ ▷ (𝟙_ H ⊗ (L).obj V) ≫ (L).obj A ◁ (g₂ ▷ (L).obj V) := by
    rw [tensorHom_def, MonoidalCategory.comp_whiskerRight_assoc]
    have hm : ((L).obj A ◁ g₂) ▷ (L).obj V ≫ (α_ ((L).obj A) ((L).obj B') ((L).obj V)).hom =
        (α_ ((L).obj A) (𝟙_ H) ((L).obj V)).hom ≫ ((L).obj A ◁ (g₂ ▷ (L).obj V)) :=
      associator_naturality_middle ((L).obj A) g₂ ((L).obj V)
    rw [hm, associator_naturality_left_assoc]
    have htri : (λ_ ((L).obj V)).inv ≫ (λ_ (𝟙_ H)).inv ▷ (L).obj V ≫
        (α_ (𝟙_ H) (𝟙_ H) ((L).obj V)).hom =
        (λ_ ((L).obj V)).inv ≫ (λ_ (𝟙_ H ⊗ (L).obj V)).inv := by
      rw [← leftUnitor_tensor_inv]
    rw [reassoc_of% htri]
  rw [reassoc_of% hmon]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyAction_naturality {F G : SimplicialPresheafDiagram D} (a : F ⟶ G)
    {x y : D} (u : (of.{u} x : ComponentCategory.{u} D) ⟶ of.{u} y) :
    homotopyAction F u ≫ (L).map (component a x) = (L).map (component a y) ≫ homotopyAction G u := by
  unfold homotopyAction
  rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    SimplicialPresheaf.Transformation.action_naturality a x y, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

private def homotopyActionIso (F : SimplicialPresheafDiagram D) {x y : D}
    (e : (of.{u} x : ComponentCategory.{u} D) ≅ of.{u} y) :
    (L).obj (F.presheaf.value y) ≅ (L).obj (F.presheaf.value x) where
  hom := homotopyAction F e.hom
  inv := homotopyAction F e.inv
  hom_inv_id := by rw [← homotopyAction_comp, e.inv_hom_id, homotopyAction_id]
  inv_hom_id := by rw [← homotopyAction_comp, e.hom_inv_id, homotopyAction_id]

/-- A map of simplicial presheaves is a geometric weak equivalence at `x` iff it is a
geometric weak equivalence at any `y` isomorphic to `x` in `ComponentCategory D`. -/
theorem component_weakEquivalence_iff_of_componentIso {F G : SimplicialPresheafDiagram D}
    (a : F ⟶ G) {x y : D} (e : (of.{u} x : ComponentCategory.{u} D) ≅ of.{u} y) :
    simplicialGeometricWeakEquivalences (component a x) ↔
      simplicialGeometricWeakEquivalences (component a y) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_L,
    simplicialGeometricWeakEquivalences_iff_isIso_L]
  have h := homotopyAction_naturality a e.hom
  let eF := homotopyActionIso F e
  let eG := homotopyActionIso G e
  have h' : eF.hom ≫ (L).map (component a x) = (L).map (component a y) ≫ eG.hom := h
  constructor
  · intro _
    exact (isIso_comp_right_iff _ eG.hom).1 (h' ▸ inferInstance)
  · intro _
    exact (isIso_comp_left_iff eF.hom _).1 (h'.symm ▸ inferInstance)

/-- If `i : B ⟶ D` is essentially surjective on homotopy categories, then `restrict i`
both preserves and reflects projective weak equivalences. -/
theorem restrict_projectiveWeakEquivalences_iff {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (hi : SimplicialFunctor.IsEssentiallySurjective i)
    {F G : SimplicialPresheafDiagram D} (a : F ⟶ G) :
    projectiveWeakEquivalences B ((restrict i).map a) ↔ projectiveWeakEquivalences D a := by
  constructor
  · intro h d
    obtain ⟨x, ⟨e⟩⟩ := hi.mem_essImage (of.{u} d)
    have hx : simplicialGeometricWeakEquivalences (component a (i.obj x)) := by
      have eq := restrict_component i a x
      exact eq ▸ h x
    exact (component_weakEquivalence_iff_of_componentIso a e).1 hx
  · intro h x
    have eq := restrict_component i a x
    exact eq.symm ▸ h (i.obj x)

end Reflection

/-! ## Step B: Homwise monomorphic equivalences (case `(*)` of HTT Prop. A.3.3.8) -/

section MonoHomCase

variable {B D : SmallSimplicialCategory.{u}}

/-- Evaluation of a simplicial presheaf at an object `x : B`. -/
abbrev evalPresheaf (B : SmallSimplicialCategory.{u}) (x : B) :
    SimplicialPresheafDiagram B ⥤ SSet.{u} :=
  (simplicialPresheafDiagramEquiv B).functor ⋙
    EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} Bᵒᵖ) (op x)

theorem evalPresheaf_map (B : SmallSimplicialCategory.{u}) (x : B)
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G) :
    (evalPresheaf B x).map a = component a x :=
  simplicialPresheafDiagramEquiv_functor_map_component B a x

/-- Cofree simplicial presheaf right adjoint to evaluation at `y : B`:
`(cofreePresheaf B y X).value z = (y ⟶[SSet] z) ⟹ X`. -/
private def cofreeAction (B : SmallSimplicialCategory.{u}) (y : B) (X : SSet.{u}) (z₁ z₂ : B) :
    (z₁ ⟶[SSet.{u}] z₂) ⊗ ((ihom (y ⟶[SSet.{u}] z₂)).obj X) ⟶
      (ihom (y ⟶[SSet.{u}] z₁)).obj X :=
  MonoidalClosed.curry
    ((α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂) _).inv ≫
      (eComp SSet.{u} y z₁ z₂ ▷ _) ≫
      (ihom.ev (y ⟶[SSet.{u}] z₂)).app X)

private theorem uncurry_injective {A B C : SSet.{u}} {f g : B ⟶ (ihom A).obj C}
    (h : MonoidalClosed.uncurry f = MonoidalClosed.uncurry g) : f = g :=
  ((ihom.adjunction A).homEquiv B C).symm.injective h

set_option backward.isDefEq.respectTransparency false in
private theorem cofreePresheafObj_hid (B : SmallSimplicialCategory.{u}) (y : B) (X : SSet.{u})
    (z : B) :
    (λ_ ((ihom (y ⟶[SSet.{u}] z)).obj X)).inv ≫
      (eId SSet.{u} z ▷ (ihom (y ⟶[SSet.{u}] z)).obj X) ≫ cofreeAction B y X z z =
      𝟙 ((ihom (y ⟶[SSet.{u}] z)).obj X) := by
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    cofreeAction, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_id_eq_ev,
    associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  have hcomp : ((y ⟶[SSet.{u}] z) ◁ eId SSet.{u} z) ≫ eComp SSet.{u} y z z = (ρ_ _).hom :=
    ((Iso.inv_comp_eq _).1 (e_comp_id SSet.{u} y z)).trans (Category.comp_id _)
  rw [hcomp, triangle_assoc_comp_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem cofreePresheafObj_hcomp (B : SmallSimplicialCategory.{u}) (y : B) (X : SSet.{u})
    (z₁ z₂ z₃ : B) :
    (α_ (z₁ ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃) ((ihom (y ⟶[SSet.{u}] z₃)).obj X)).inv ≫
      (eComp SSet.{u} z₁ z₂ z₃ ▷ (ihom (y ⟶[SSet.{u}] z₃)).obj X) ≫ cofreeAction B y X z₁ z₃ =
      ((z₁ ⟶[SSet.{u}] z₂) ◁ cofreeAction B y X z₂ z₃) ≫ cofreeAction B y X z₁ z₂ := by
  apply uncurry_injective
  simp only [MonoidalClosed.uncurry_natural_left, cofreeAction, MonoidalClosed.uncurry_curry]
  let H := (ihom (y ⟶[SSet.{u}] z₃)).obj X
  have hassoc : (y ⟶[SSet.{u}] z₁) ◁ eComp SSet.{u} z₁ z₂ z₃ ≫ eComp SSet.{u} y z₁ z₃ =
      (α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃)).inv ≫
        (eComp SSet.{u} y z₁ z₂ ▷ (z₂ ⟶[SSet.{u}] z₃)) ≫ eComp SSet.{u} y z₂ z₃ :=
    (e_assoc SSet.{u} y z₁ z₂ z₃).symm
  have hev : (y ⟶[SSet.{u}] z₂) ◁ cofreeAction B y X z₂ z₃ ≫
      (ihom.ev (y ⟶[SSet.{u}] z₂)).app X =
      (α_ (y ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃) H).inv ≫
        (eComp SSet.{u} y z₂ z₃ ▷ H) ≫ (ihom.ev (y ⟶[SSet.{u}] z₃)).app X := by
    rw [← MonoidalClosed.uncurry_eq, cofreeAction, MonoidalClosed.uncurry_curry]
  have hlhs : (y ⟶[SSet.{u}] z₁) ◁ (α_ (z₁ ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃) H).inv ≫
      (y ⟶[SSet.{u}] z₁) ◁ (eComp SSet.{u} z₁ z₂ z₃ ▷ H) ≫
      (α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₃) H).inv ≫
      (eComp SSet.{u} y z₁ z₃ ▷ H) ≫ (ihom.ev (y ⟶[SSet.{u}] z₃)).app X =
      ((y ⟶[SSet.{u}] z₁) ◁ (α_ (z₁ ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃) H).inv ≫
        (α_ (y ⟶[SSet.{u}] z₁) ((z₁ ⟶[SSet.{u}] z₂) ⊗ (z₂ ⟶[SSet.{u}] z₃)) H).inv ≫
        ((α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃)).inv ▷ H)) ≫
        ((eComp SSet.{u} y z₁ z₂ ▷ (z₂ ⟶[SSet.{u}] z₃)) ▷ H) ≫
        (eComp SSet.{u} y z₂ z₃ ▷ H) ≫ (ihom.ev (y ⟶[SSet.{u}] z₃)).app X := by
    rw [associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      hassoc, MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc]
    simp only [Category.assoc]
  have hrhs : (y ⟶[SSet.{u}] z₁) ◁ ((z₁ ⟶[SSet.{u}] z₂) ◁ cofreeAction B y X z₂ z₃) ≫
      (α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂) _).inv ≫
      (eComp SSet.{u} y z₁ z₂ ▷ _) ≫ (ihom.ev (y ⟶[SSet.{u}] z₂)).app X =
      ((α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂) ((z₂ ⟶[SSet.{u}] z₃) ⊗ H)).inv ≫
        (α_ ((y ⟶[SSet.{u}] z₁) ⊗ (z₁ ⟶[SSet.{u}] z₂)) (z₂ ⟶[SSet.{u}] z₃) H).inv) ≫
        ((eComp SSet.{u} y z₁ z₂ ▷ (z₂ ⟶[SSet.{u}] z₃)) ▷ H) ≫
        (eComp SSet.{u} y z₂ z₃ ▷ H) ≫ (ihom.ev (y ⟶[SSet.{u}] z₃)).app X := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, hev,
      associator_inv_naturality_left_assoc, Category.assoc]
  change (y ⟶[SSet.{u}] z₁) ◁ (α_ (z₁ ⟶[SSet.{u}] z₂) (z₂ ⟶[SSet.{u}] z₃) H).inv ≫
      (y ⟶[SSet.{u}] z₁) ◁ (eComp SSet.{u} z₁ z₂ z₃ ▷ H) ≫
      (α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₃) H).inv ≫
      (eComp SSet.{u} y z₁ z₃ ▷ H) ≫ (ihom.ev (y ⟶[SSet.{u}] z₃)).app X =
      (y ⟶[SSet.{u}] z₁) ◁ ((z₁ ⟶[SSet.{u}] z₂) ◁ cofreeAction B y X z₂ z₃) ≫
      (α_ (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂) _).inv ≫
      (eComp SSet.{u} y z₁ z₂ ▷ _) ≫ (ihom.ev (y ⟶[SSet.{u}] z₂)).app X
  rw [hlhs, hrhs, ← pentagon_inv]

private def cofreePresheafObj (B : SmallSimplicialCategory.{u}) (y : B) (X : SSet.{u}) :
    SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction
    (fun z ↦ (ihom (y ⟶[SSet.{u}] z)).obj X)
    (cofreeAction B y X)
    (cofreePresheafObj_hid B y X)
    (cofreePresheafObj_hcomp B y X)⟩

private theorem cofreePresheafObj_action (B : SmallSimplicialCategory.{u}) (y : B) (X : SSet.{u})
    (z₁ z₂ : B) :
    (cofreePresheafObj B y X).presheaf.action z₁ z₂ = cofreeAction B y X z₁ z₂ :=
  SimplicialPresheaf.ofAction_action (fun z ↦ (ihom (y ⟶[SSet.{u}] z)).obj X)
    (cofreeAction B y X) (cofreePresheafObj_hid B y X) (cofreePresheafObj_hcomp B y X) z₁ z₂

set_option backward.isDefEq.respectTransparency false in
private def cofreeToFun (B : SmallSimplicialCategory.{u}) (y : B)
    (F : SimplicialPresheafDiagram B) (X : SSet.{u})
    (g : F.presheaf.value y ⟶ X) : F ⟶ cofreePresheafObj B y X :=
  SimplicialPresheaf.Transformation.ofAction
    (fun z ↦ MonoidalClosed.curry (F.presheaf.action y z ≫ g))
    (fun z₁ z₂ ↦ by
      apply uncurry_injective
      rw [cofreePresheafObj_action, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left, cofreeAction,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      dsimp only [Opposite.unop_op]
      have ha := associator_inv_naturality_right (y ⟶[SSet.{u}] z₁) (z₁ ⟶[SSet.{u}] z₂)
        (MonoidalClosed.curry (F.presheaf.action y z₂ ≫ g))
      rw [reassoc_of% ha, whisker_exchange_assoc]
      have hev : (y ⟶[SSet.{u}] z₂) ◁ MonoidalClosed.curry (F.presheaf.action y z₂ ≫ g) ≫
          (ihom.ev (y ⟶[SSet.{u}] z₂)).app X = F.presheaf.action y z₂ ≫ g := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [hev]
      have hcomp := F.presheaf.action_comp y z₁ z₂
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← hcomp]
      simp only [Category.assoc])

private theorem cofreeToFun_component (B : SmallSimplicialCategory.{u}) (y : B)
    (F : SimplicialPresheafDiagram B) (X : SSet.{u})
    (g : F.presheaf.value y ⟶ X) (z : B) :
    component (cofreeToFun B y F X g) z = MonoidalClosed.curry (F.presheaf.action y z ≫ g) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ z

private def cofreeInvFun (B : SmallSimplicialCategory.{u}) (y : B)
    (F : SimplicialPresheafDiagram B) (X : SSet.{u})
    (a : F ⟶ cofreePresheafObj B y X) : F.presheaf.value y ⟶ X :=
  (λ_ (F.presheaf.value y)).inv ≫ (eId SSet.{u} y ▷ F.presheaf.value y) ≫
    MonoidalClosed.uncurry (component a y)

set_option backward.isDefEq.respectTransparency false in
private def cofreeHomEquiv (B : SmallSimplicialCategory.{u}) (y : B)
    (F : SimplicialPresheafDiagram B) (X : SSet.{u}) :
    ((evalPresheaf B y).obj F ⟶ X) ≃ (F ⟶ cofreePresheafObj B y X) where
  toFun := cofreeToFun B y F X
  invFun := cofreeInvFun B y F X
  left_inv g := by
    dsimp only [cofreeInvFun]
    rw [cofreeToFun_component, MonoidalClosed.uncurry_curry]
    have hid : (λ_ (F.presheaf.value y)).inv ≫ (eId SSet.{u} y ▷ F.presheaf.value y) ≫
        F.presheaf.action y y = 𝟙 _ := F.presheaf.action_id y
    rw [← Category.assoc, ← Category.assoc]
    have hid' : ((λ_ (F.presheaf.value y)).inv ≫ (eId SSet.{u} y ▷ F.presheaf.value y)) ≫
        F.presheaf.action y y = 𝟙 _ := by simpa only [Category.assoc] using hid
    rw [hid', Category.id_comp]
  right_inv a := by
    apply hom_ext
    intro z
    rw [cofreeToFun_component]
    apply uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    change F.presheaf.action y z ≫ (λ_ (F.presheaf.value y)).inv ≫
      (eId SSet.{u} y ▷ F.presheaf.value y) ≫ MonoidalClosed.uncurry (component a y) = _
    have hnat := SimplicialPresheaf.Transformation.action_naturality a y z
    rw [cofreePresheafObj_action] at hnat
    have hu := congrArg (fun k ↦ (λ_ _).inv ≫ (eId SSet.{u} y ▷ _) ≫ MonoidalClosed.uncurry k) hnat
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      cofreeAction, MonoidalClosed.uncurry_curry] at hu
    have hlhs : (λ_ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)).inv ≫
        (eId SSet.{u} y ▷ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)) ≫
        ((y ⟶[SSet.{u}] y) ◁ F.presheaf.action y z) ≫
        MonoidalClosed.uncurry (component a y) =
        F.presheaf.action y z ≫ (λ_ (F.presheaf.value y)).inv ≫
        (eId SSet.{u} y ▷ F.presheaf.value y) ≫ MonoidalClosed.uncurry (component a y) := by
      rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
    have hrhs : (λ_ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)).inv ≫
        (eId SSet.{u} y ▷ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)) ≫
        ((y ⟶[SSet.{u}] y) ◁ ((y ⟶[SSet.{u}] z) ◁ component a z)) ≫
        (α_ (y ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) _).inv ≫
        (eComp SSet.{u} y y z ▷ _) ≫ (ihom.ev (y ⟶[SSet.{u}] z)).app X =
        MonoidalClosed.uncurry (component a z) := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      have hid : (λ_ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)).inv ≫
          (eId SSet.{u} y ▷ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)) ≫
          (α_ (y ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (F.presheaf.value z)).inv ≫
          (eComp SSet.{u} y y z ▷ F.presheaf.value z) = 𝟙 _ := by
        rw [associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight]
        have hcomp : (eId SSet.{u} y ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} y y z = (λ_ _).hom :=
          ((Iso.inv_comp_eq _).1 (e_id_comp SSet.{u} y z)).trans (Category.comp_id _)
        rw [hcomp]
        have hl : (λ_ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)).inv ≫
            (α_ (𝟙_ SSet.{u}) (y ⟶[SSet.{u}] z) (F.presheaf.value z)).inv ≫
            ((λ_ (y ⟶[SSet.{u}] z)).hom ▷ F.presheaf.value z) = 𝟙 _ := by
          rw [leftUnitor_tensor_inv, Category.assoc, Iso.hom_inv_id_assoc,
            ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
        exact hl
      rw [reassoc_of% hid, ← MonoidalClosed.uncurry_eq]
    rw [← hlhs, hu]
    exact hrhs

set_option backward.isDefEq.respectTransparency false in
private theorem cofreeHomEquiv_naturality (B : SmallSimplicialCategory.{u}) (y : B)
    (F' F : SimplicialPresheafDiagram B) (X : SSet.{u}) (f : F' ⟶ F)
    (g : (evalPresheaf B y).obj F ⟶ X) :
    cofreeHomEquiv B y F' X ((evalPresheaf B y).map f ≫ g) = f ≫ cofreeHomEquiv B y F X g := by
  apply hom_ext
  intro z
  rw [component_comp]
  dsimp only [cofreeHomEquiv, Equiv.coe_fn_mk]
  rw [cofreeToFun_component, cofreeToFun_component]
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, evalPresheaf_map, ← Category.assoc,
    SimplicialPresheaf.Transformation.action_naturality f y z, Category.assoc]

/-- Right adjoint to evaluation of simplicial presheaves at `y : B`. -/
private def cofreePresheaf (B : SmallSimplicialCategory.{u}) (y : B) :
    SSet.{u} ⥤ SimplicialPresheafDiagram B :=
  Adjunction.rightAdjointOfEquiv (cofreeHomEquiv B y) (cofreeHomEquiv_naturality B y)

private def evalPresheafAdjunction (B : SmallSimplicialCategory.{u}) (y : B) :
    evalPresheaf B y ⊣ cofreePresheaf B y :=
  Adjunction.adjunctionOfEquivRight (cofreeHomEquiv B y) (cofreeHomEquiv_naturality B y)

/-! ### Adjunction between pushout-comparison maps and pullback-corner maps -/

section PushoutPullbackLifting

variable {𝒞 : Type u₁} {𝒟 : Type u₂} [Category.{v₁} 𝒞] [Category.{v₂} 𝒟]
  [HasPullbacks 𝒞] [HasPushouts 𝒟]
  {A B' : 𝒞 ⥤ 𝒟} {R_A R_B : 𝒟 ⥤ 𝒞}
  (adjA : A ⊣ R_A) (adjB : B' ⊣ R_B) (α : A ⟶ B')

private def mateTrans : R_B ⟶ R_A where
  app Z := adjA.homEquiv (R_B.obj Z) Z (α.app (R_B.obj Z) ≫ adjB.counit.app Z)
  naturality Z₁ Z₂ g := by
    rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
    congr 1
    rw [α.naturality_assoc, Category.assoc]
    exact congrArg (α.app (R_B.obj Z₁) ≫ ·) (adjB.counit.naturality g)

omit [HasPullbacks 𝒞] [HasPushouts 𝒟] in
private theorem mateTrans_homEquiv {F : 𝒞} {Z : 𝒟} (g : B'.obj F ⟶ Z) :
    adjA.homEquiv F Z (α.app F ≫ g) = adjB.homEquiv F Z g ≫ (mateTrans adjA adjB α).app Z := by
  dsimp [mateTrans]
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [α.naturality_assoc]
  congr 1
  rw [Adjunction.homEquiv_unit]
  simp [Category.assoc]

omit [HasPullbacks 𝒞] [HasPushouts 𝒟] in
private theorem mateTrans_homEquiv_symm {F : 𝒞} {Z : 𝒟} (h : F ⟶ R_B.obj Z) :
    α.app F ≫ (adjB.homEquiv F Z).symm h =
      (adjA.homEquiv F Z).symm (h ≫ (mateTrans adjA adjB α).app Z) := by
  apply (adjA.homEquiv F Z).injective
  rw [Equiv.apply_symm_apply, mateTrans_homEquiv, Equiv.apply_symm_apply]

private def pullbackCorner {X Y : 𝒟} (p : X ⟶ Y) :
    R_B.obj X ⟶ pullback (R_A.map p) ((mateTrans adjA adjB α).app Y) :=
  pullback.lift ((mateTrans adjA adjB α).app X) (R_B.map p)
    ((mateTrans adjA adjB α).naturality p).symm

private def pushoutComparison {F G : 𝒞} (f : F ⟶ G) :
    pushout (α.app F) (A.map f) ⟶ B'.obj G :=
  pushout.desc (B'.map f) (α.app G) (α.naturality f).symm

private theorem pushoutComparison_hasLiftingProperty_iff {F G : 𝒞} (f : F ⟶ G)
    {X Y : 𝒟} (p : X ⟶ Y) :
    HasLiftingProperty (pushoutComparison α f) p ↔
      HasLiftingProperty f (pullbackCorner adjA adjB α p) := by
  constructor
  · intro h
    refine ⟨fun {u b} sq ↦ ?_⟩
    let u₁ : B'.obj F ⟶ X := (adjB.homEquiv F X).symm u
    let u₂ : A.obj G ⟶ X := (adjA.homEquiv G X).symm (b ≫ pullback.fst _ _)
    let v : B'.obj G ⟶ Y := (adjB.homEquiv G Y).symm (b ≫ pullback.snd _ _)
    have hcomp : α.app F ≫ u₁ = A.map f ≫ u₂ := by
      dsimp only [u₁, u₂]
      rw [mateTrans_homEquiv_symm, ← adjA.homEquiv_naturality_left_symm]
      congr 1
      have hfst := congrArg (· ≫ pullback.fst _ _) sq.w
      simp only [Category.assoc, pullbackCorner, pullback.lift_fst] at hfst
      exact hfst
    let top : pushout (α.app F) (A.map f) ⟶ X := pushout.desc u₁ u₂ hcomp
    have hsq : top ≫ p = pushoutComparison α f ≫ v := by
      apply pushout.hom_ext
      · simp only [pushoutComparison, top, pushout.inl_desc_assoc]
        dsimp only [u₁, v]
        rw [← adjB.homEquiv_naturality_left_symm, ← adjB.homEquiv_naturality_right_symm]
        congr 1
        have hsnd := congrArg (· ≫ pullback.snd _ _) sq.w
        simp only [Category.assoc, pullbackCorner, pullback.lift_snd] at hsnd
        exact hsnd
      · simp only [pushoutComparison, top, pushout.inr_desc_assoc]
        dsimp only [u₂, v]
        rw [mateTrans_homEquiv_symm, ← adjA.homEquiv_naturality_right_symm]
        congr 1
        rw [Category.assoc, pullback.condition, ← Category.assoc]
    obtain ⟨lift⟩ := (h.sq_hasLift ⟨hsq⟩).exists_lift
    let l' : G ⟶ R_B.obj X := adjB.homEquiv G X lift.l
    refine CommSq.HasLift.mk' ⟨l', ?_, ?_⟩
    · dsimp only [l']
      rw [← adjB.homEquiv_naturality_left]
      have hl1 := congrArg (pushout.inl _ _ ≫ ·) lift.fac_left
      simp only [pushoutComparison, top, pushout.inl_desc_assoc, pushout.inl_desc] at hl1
      rw [hl1]
      exact Equiv.apply_symm_apply _ _
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullbackCorner, pullback.lift_fst]
        rw [← mateTrans_homEquiv]
        have hl2 := congrArg (pushout.inr _ _ ≫ ·) lift.fac_left
        simp only [pushoutComparison, top, pushout.inr_desc_assoc, pushout.inr_desc] at hl2
        rw [hl2]
        exact Equiv.apply_symm_apply _ _
      · simp only [Category.assoc, pullbackCorner, pullback.lift_snd]
        dsimp only [l']
        rw [← adjB.homEquiv_naturality_right, lift.fac_right]
        exact Equiv.apply_symm_apply _ _
  · intro h
    refine ⟨fun {top v} sq ↦ ?_⟩
    let u₁ : B'.obj F ⟶ X := pushout.inl _ _ ≫ top
    let u₂ : A.obj G ⟶ X := pushout.inr _ _ ≫ top
    let u' : F ⟶ R_B.obj X := adjB.homEquiv F X u₁
    let b₁ : G ⟶ R_A.obj X := adjA.homEquiv G X u₂
    let b₂ : G ⟶ R_B.obj Y := adjB.homEquiv G Y v
    have hb : b₁ ≫ R_A.map p = b₂ ≫ (mateTrans adjA adjB α).app Y := by
      dsimp only [b₁, b₂]
      rw [← adjA.homEquiv_naturality_right, ← mateTrans_homEquiv]
      congr 1
      have hr := congrArg (pushout.inr _ _ ≫ ·) sq.w
      simp only [pushoutComparison, pushout.inr_desc_assoc] at hr
      dsimp only [u₂]
      exact (Category.assoc _ _ _).trans hr
    let b' : G ⟶ pullback (R_A.map p) ((mateTrans adjA adjB α).app Y) :=
      pullback.lift b₁ b₂ hb
    have hsq : u' ≫ pullbackCorner adjA adjB α p = f ≫ b' := by
      apply pullback.hom_ext
      · simp only [Category.assoc, b', pullbackCorner, pullback.lift_fst]
        dsimp only [u', b₁]
        rw [← adjA.homEquiv_naturality_left, ← mateTrans_homEquiv]
        congr 1
        dsimp only [u₁, u₂]
        rw [← Category.assoc, ← Category.assoc, pushout.condition]
      · simp only [Category.assoc, b', pullbackCorner, pullback.lift_snd]
        dsimp only [u', b₂]
        rw [← adjB.homEquiv_naturality_left, ← adjB.homEquiv_naturality_right]
        congr 1
        have hl := congrArg (pushout.inl _ _ ≫ ·) sq.w
        simp only [pushoutComparison, pushout.inl_desc_assoc] at hl
        dsimp only [u₁]
        exact (Category.assoc _ _ _).trans hl
    obtain ⟨lift⟩ := (h.sq_hasLift ⟨hsq⟩).exists_lift
    let l : B'.obj G ⟶ X := (adjB.homEquiv G X).symm lift.l
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply pushout.hom_ext
      · simp only [pushoutComparison, pushout.inl_desc_assoc]
        dsimp only [l]
        rw [← adjB.homEquiv_naturality_left_symm, lift.fac_left]
        exact Equiv.symm_apply_apply _ _
      · simp only [pushoutComparison, pushout.inr_desc_assoc]
        dsimp only [l]
        rw [mateTrans_homEquiv_symm]
        have hfst := congrArg (· ≫ pullback.fst _ _) lift.fac_right
        simp only [Category.assoc, pullbackCorner, b', pullback.lift_fst] at hfst
        rw [hfst]
        exact Equiv.symm_apply_apply _ _
    · dsimp only [l]
      rw [← adjB.homEquiv_naturality_right_symm]
      have hsnd := congrArg (· ≫ pullback.snd _ _) lift.fac_right
      simp only [Category.assoc, pullbackCorner, b', pullback.lift_snd] at hsnd
      rw [hsnd]
      exact Equiv.symm_apply_apply _ _

end PushoutPullbackLifting

/-! ### Free presheaves and the pushout-product identification -/

private abbrev DiagCat (B : SmallSimplicialCategory.{u}) :=
  SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Bᵒᵖ)

private def diagEval (B : SmallSimplicialCategory.{u}) (y : B) : DiagCat B ⥤ SSet.{u} :=
  EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} Bᵒᵖ) (op y)

private def diagCofree (B : SmallSimplicialCategory.{u}) (y : B) : SSet.{u} ⥤ DiagCat B :=
  cofreePresheaf B y ⋙ (simplicialPresheafDiagramEquiv B).functor

private def diagEvalAdjunction (B : SmallSimplicialCategory.{u}) (y : B) :
    diagEval B y ⊣ diagCofree B y :=
  let E := simplicialPresheafDiagramEquiv B
  let adj₁ : E.inverse ⋙ evalPresheaf B y ⊣ cofreePresheaf B y ⋙ E.functor :=
    E.symm.toAdjunction.comp (evalPresheafAdjunction B y)
  let heq : E.inverse ⋙ evalPresheaf B y ≅ diagEval B y :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso (diagEval B y) ≪≫
      Functor.leftUnitor _
  adj₁.ofNatIsoLeft heq

private def diagExtEval (i : B ⟶ D) (y : B) : DiagCat B ⥤ SSet.{u} :=
  (simplicialPresheafDiagramEquiv B).inverse ⋙ extend i ⋙ evalPresheaf D (i.obj y)

private def diagExtCofree (i : B ⟶ D) (y : B) : SSet.{u} ⥤ DiagCat B :=
  cofreePresheaf D (i.obj y) ⋙ restrict i ⋙ (simplicialPresheafDiagramEquiv B).functor

private def diagExtEvalAdjunction (i : B ⟶ D) (y : B) :
    diagExtEval i y ⊣ diagExtCofree i y :=
  (simplicialPresheafDiagramEquiv B).symm.toAdjunction.comp
    ((extendAdjunction i).comp (evalPresheafAdjunction D (i.obj y)))

set_option backward.isDefEq.respectTransparency false in
private def diagUnitAt (i : B ⟶ D) (y : B) : diagEval B y ⟶ diagExtEval i y where
  app F := component ((extendAdjunction i).unit.app ((simplicialPresheafDiagramEquiv B).inverse.obj F)) y
  naturality F G a := by
    have hn := (extendAdjunction i).unit.naturality ((simplicialPresheafDiagramEquiv B).inverse.map a)
    have hc := congrArg (fun k ↦ component k y) hn
    simp only [Functor.id_map, Functor.comp_map, component_comp, restrict_component] at hc
    change EnrichedFunctorCategory.component a (op y) ≫ _ = _ ≫
      (evalPresheaf D (i.obj y)).map ((extend i).map ((simplicialPresheafDiagramEquiv B).inverse.map a))
    rw [evalPresheaf_map, ← simplicialDiagramToPresheaf_map_component B a y]
    exact hc

private def diagFree (B : SmallSimplicialCategory.{u}) (x : B) : SSet.{u} ⥤ DiagCat B :=
  simplicialEnrichedTensors.freeEvaluation (C := EnrichedCat.of SSet.{u} Bᵒᵖ) (op x)

private def diagFreeAdjunction (B : SmallSimplicialCategory.{u}) (x : B) :
    diagFree B x ⊣ diagEval B x :=
  simplicialEnrichedTensors.freeEvaluationAdjunction (C := EnrichedCat.of SSet.{u} Bᵒᵖ) (op x)

private def diagExtFree (i : B ⟶ D) (x : B) : SSet.{u} ⥤ DiagCat D :=
  diagFree B x ⋙ (simplicialPresheafDiagramEquiv B).inverse ⋙ extend i ⋙
    (simplicialPresheafDiagramEquiv D).functor

private def diagExtFreeAdjunction (i : B ⟶ D) (x : B) :
    diagExtFree i x ⊣ diagEval D (i.obj x) := by
  let E_B := simplicialPresheafDiagramEquiv B
  let E_D := simplicialPresheafDiagramEquiv D
  let adj₁ := (diagFreeAdjunction B x).comp
    (E_B.symm.toAdjunction.comp ((extendAdjunction i).comp E_D.toAdjunction))
  let eR : (E_D.inverse ⋙ restrict i ⋙ E_B.functor ⋙ diagEval B x) ≅ diagEval D (i.obj x) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun a ↦ by
      simp only [Functor.comp_map, Iso.refl_hom]
      change EnrichedFunctorCategory.component
        ((simplicialPresheafToDiagram B).map ((restrict i).map ((simplicialDiagramToPresheaf D).map a))) (op x) ≫
        𝟙 _ = 𝟙 _ ≫ EnrichedFunctorCategory.component a (op (i.obj x))
      rw [Category.comp_id, Category.id_comp, simplicialPresheafToDiagram_map_component,
        restrict_component, simplicialDiagramToPresheaf_map_component])
  exact adj₁.ofNatIsoRight eR

/-- Natural isomorphism `extend i (free x K) ≅ free (i.obj x) K`. -/
private def diagExtFreeIso (i : B ⟶ D) (x : B) :
    diagExtFree i x ≅ diagFree D (i.obj x) :=
  Adjunction.leftAdjointUniq (diagExtFreeAdjunction i x) (diagFreeAdjunction D (i.obj x))

set_option backward.isDefEq.respectTransparency false in
/-- Explicitly, the unit `diagUnitAt i y` on `free x K`, postcomposed with `diagExtFreeIso`,
is simply `K ◁ i.map y x : K ⊗ (y ⟶[SSet] x) ⟶ K ⊗ (i.obj y ⟶[SSet] i.obj x)`. -/
private theorem diagUnitAt_free (i : B ⟶ D) (x y : B) (K : SSet.{u}) :
    (diagUnitAt i y).app ((diagFree B x).obj K) ≫
      EnrichedFunctorCategory.component ((diagExtFreeIso i x).hom.app K) (op (i.obj y)) =
      K ◁ i.map y x := by
  let E_B := simplicialPresheafDiagramEquiv B
  let E_D := simplicialPresheafDiagramEquiv D
  let T := simplicialEnrichedTensors.{u}
  let target : DiagCat B :=
    E_B.functor.obj ((restrict i).obj (E_D.inverse.obj ((diagFree D (i.obj x)).obj K)))
  have htarget_map (z₁ z₂ : Bᵒᵖ) :
      target.toEnrichedFunctor.map z₁ z₂ =
        i.map z₂.unop z₁.unop ≫
          T.freeAction K (op (i.obj x)) (op (i.obj z₁.unop)) (op (i.obj z₂.unop)) := by
    apply uncurry_injective
    have hact : ((restrict i).obj (E_D.inverse.obj ((diagFree D (i.obj x)).obj K))).presheaf.action
        z₂.unop z₁.unop =
        (i.map z₂.unop z₁.unop ▷ _) ≫
          (E_D.inverse.obj ((diagFree D (i.obj x)).obj K)).presheaf.action
            (i.obj z₂.unop) (i.obj z₁.unop) :=
      restrict_action i _ z₂.unop z₁.unop
    -- Unfold `SimplicialPresheaf.action` (`β_ ≫ uncurry map`).
    change MonoidalClosed.uncurry (target.toEnrichedFunctor.map z₁ z₂) = _
    have hbraid : (β_ (z₂.unop ⟶[SSet.{u}] z₁.unop) _).hom ≫
        MonoidalClosed.uncurry (target.toEnrichedFunctor.map z₁ z₂) =
        ((restrict i).obj (E_D.inverse.obj ((diagFree D (i.obj x)).obj K))).presheaf.action
          z₂.unop z₁.unop := rfl
    have hbraid2 : (β_ (i.obj z₂.unop ⟶[SSet.{u}] i.obj z₁.unop) _).hom ≫
        MonoidalClosed.uncurry (T.freeAction K (op (i.obj x)) (op (i.obj z₁.unop)) (op (i.obj z₂.unop))) =
        (E_D.inverse.obj ((diagFree D (i.obj x)).obj K)).presheaf.action
          (i.obj z₂.unop) (i.obj z₁.unop) := rfl
    apply (cancel_epi (β_ (z₂.unop ⟶[SSet.{u}] z₁.unop) _).hom).1
    rw [hbraid, hact, ← hbraid2, MonoidalClosed.uncurry_natural_left,
      ← BraidedCategory.braiding_naturality_left_assoc]
    rfl
  let ψ : (diagFree B x).obj K ⟶ target :=
    EnrichedFunctorCategory.homOfOrdinaryComponents (V := SSet.{u})
      (fun z : Bᵒᵖ ↦ K ◁ i.map z.unop x) (by
        intro z₁ z₂
        change T.freeAction K (op x) z₁ z₂ ≫ eHomWhiskerLeft SSet.{u} _ (K ◁ i.map z₂.unop x) =
          target.toEnrichedFunctor.map z₁ z₂ ≫ eHomWhiskerRight SSet.{u} (K ◁ i.map z₁.unop x) _
        apply (T.equiv K).injective
        rw [T.equiv_postcomp, T.equiv_freeAction, Category.assoc,
          ← simplicialEnrichedTensors_tensorParameter_map K (i.map z₂.unop x),
          T.unit_tensorParameter_map]
        have hpre : T.equiv K (target.toEnrichedFunctor.map z₁ z₂ ≫
            eHomWhiskerRight SSet.{u} (K ◁ i.map z₁.unop x) _) =
            (T.homEquiv K (op x ⟶[SSet.{u}] z₁) _ (K ◁ i.map z₁.unop x) ⊗ₘ
              target.toEnrichedFunctor.map z₁ z₂) ≫
              eComp SSet.{u} K _ _ :=
          T.equiv_precomp K (target.toEnrichedFunctor.map z₁ z₂) (K ◁ i.map z₁.unop x)
        refine Eq.trans ?_ hpre.symm
        rw [htarget_map z₁ z₂]
        have hhom : T.homEquiv K (op x ⟶[SSet.{u}] z₁) _ (K ◁ i.map z₁.unop x) =
            i.map z₁.unop x ≫ T.unit K (op (i.obj x) ⟶[SSet.{u}] op (i.obj z₁.unop)) := by
          rw [T.homEquiv_apply, ← simplicialEnrichedTensors_tensorParameter_map K (i.map z₁.unop x),
            T.unit_tensorParameter_map]
          rfl
        rw [hhom, ← tensorHom_comp_tensorHom_assoc]
        have hfa : (T.unit K (op (i.obj x) ⟶[SSet.{u}] op (i.obj z₁.unop)) ⊗ₘ
            T.freeAction K (op (i.obj x)) (op (i.obj z₁.unop)) (op (i.obj z₂.unop))) ≫
            eComp SSet.{u} K (K ⊗ (i.obj z₁.unop ⟶[SSet.{u}] i.obj x)) (target.toEnrichedFunctor.obj z₂) =
            eComp SSet.{u} (op (i.obj x)) (op (i.obj z₁.unop)) (op (i.obj z₂.unop)) ≫
              T.unit K (op (i.obj x) ⟶[SSet.{u}] op (i.obj z₂.unop)) :=
          T.equiv_freeAction K (op (i.obj x)) (op (i.obj z₁.unop)) (op (i.obj z₂.unop))
        rw [hfa]
        have hicomp : eComp SSet.{u} (op x) z₁ z₂ ≫ i.map z₂.unop x =
            (i.map z₁.unop x ⊗ₘ i.map z₂.unop z₁.unop) ≫
              eComp SSet.{u} (op (i.obj x)) (op (i.obj z₁.unop)) (op (i.obj z₂.unop)) := by
          change (β_ _ _).hom ≫ eComp SSet.{u} z₂.unop z₁.unop x ≫ i.map z₂.unop x =
            (i.map z₁.unop x ⊗ₘ i.map z₂.unop z₁.unop) ≫
              (β_ _ _).hom ≫ eComp SSet.{u} (i.obj z₂.unop) (i.obj z₁.unop) (i.obj x)
          rw [i.map_comp, BraidedCategory.braiding_naturality_assoc]
        rw [← Category.assoc, hicomp, Category.assoc]
        rfl)
  let lhs : (diagFree B x).obj K ⟶ target :=
    E_B.functor.map ((extendAdjunction i).unit.app (E_B.inverse.obj ((diagFree B x).obj K)) ≫
      (restrict i).map (E_D.inverse.map ((diagExtFreeIso i x).hom.app K)))
  have hcomp_eq : lhs = ψ := by
    rw [← T.fromFree_unique (op x) lhs, ← T.fromFree_unique (op x) ψ]
    congr 1
    have hψ : T.generator (op x) K ≫ EnrichedFunctorCategory.component ψ (op x) =
        T.generator (op (i.obj x)) K := by
      rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents]
      apply (eHomEquiv SSet.{u}).injective
      have h1 : eHomEquiv SSet.{u} (T.generator (op x) K ≫ (K ◁ i.map x x)) =
          eId SSet.{u} (op x) ≫ T.unit K (op x ⟶[SSet.{u}] op x) ≫
            eHomWhiskerLeft SSet.{u} K (K ◁ i.map x x) := by
        rw [EnrichedTensors.element_postcomp, EnrichedTensors.generator, Equiv.apply_symm_apply,
          Category.assoc]
      have h2 : eHomEquiv SSet.{u} (T.generator (op (i.obj x)) K) =
          eId SSet.{u} (op (i.obj x)) ≫ T.unit K (op (i.obj x) ⟶[SSet.{u}] op (i.obj x)) :=
        (eHomEquiv SSet.{u}).apply_symm_apply _
      change eHomEquiv SSet.{u} (T.generator (op x) K ≫ (K ◁ i.map x x)) =
        eHomEquiv SSet.{u} (T.generator (op (i.obj x)) K)
      rw [h1, h2, ← simplicialEnrichedTensors_tensorParameter_map K (i.map x x),
        T.unit_tensorParameter_map]
      have hid : eId SSet.{u} (op x) ≫ i.map x x = eId SSet.{u} (op (i.obj x)) := i.map_id x
      rw [← Category.assoc, hid]
      rfl
    rw [hψ]
    have hgen : (diagExtFreeAdjunction i x).unit.app K ≫
        (diagEval D (i.obj x)).map ((diagExtFreeIso i x).hom.app K) =
        (diagFreeAdjunction D (i.obj x)).unit.app K :=
      Adjunction.unit_leftAdjointUniq_hom_app (diagExtFreeAdjunction i x)
        (diagFreeAdjunction D (i.obj x)) K
    have h1 : (diagFreeAdjunction B x).unit.app K = T.generator (op x) K := by
      change T.generator (op x) K ≫
        EnrichedFunctorCategory.component (𝟙 ((diagFree B x).obj K)) (op x) = _
      have hid : EnrichedFunctorCategory.component (𝟙 ((diagFree B x).obj K)) (op x) = 𝟙 _ :=
        EnrichedFunctorCategory.component_id _ _
      rw [hid]
      exact Category.comp_id _
    have hD_eq : (diagFreeAdjunction D (i.obj x)).unit.app K = T.generator (op (i.obj x)) K := by
      change T.generator (op (i.obj x)) K ≫
        EnrichedFunctorCategory.component (𝟙 ((diagFree D (i.obj x)).obj K)) (op (i.obj x)) = _
      have hid : EnrichedFunctorCategory.component (𝟙 ((diagFree D (i.obj x)).obj K)) (op (i.obj x)) = 𝟙 _ :=
        EnrichedFunctorCategory.component_id _ _
      rw [hid]
      exact Category.comp_id _
    have hlhs_eq : T.generator (op x) K ≫ EnrichedFunctorCategory.component lhs (op x) =
        (diagExtFreeAdjunction i x).unit.app K ≫
          (diagEval D (i.obj x)).map ((diagExtFreeIso i x).hom.app K) := by
      have h2 : (diagExtFreeAdjunction i x).unit.app K =
          (diagFreeAdjunction B x).unit.app K ≫
            EnrichedFunctorCategory.component
              (E_B.functor.map ((extendAdjunction i).unit.app (E_B.inverse.obj ((diagFree B x).obj K)))) (op x) := by
        have hunit : (diagExtFreeAdjunction i x).unit.app K =
            (diagExtFreeAdjunction i x).homEquiv K ((diagExtFree i x).obj K) (𝟙 _) := by
          rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
          exact (Category.comp_id _).symm
        rw [hunit, diagExtFreeAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
          Adjunction.comp_homEquiv, Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
        change (diagFreeAdjunction B x).homEquiv K _
          (E_B.symm.toAdjunction.homEquiv ((diagFree B x).obj K) _
            ((extendAdjunction i).homEquiv _ _
              (E_D.toAdjunction.homEquiv _ ((diagExtFree i x).obj K) (𝟙 _)))) ≫ 𝟙 _ = _
        rw [Category.comp_id, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
          Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
        simp only [Equivalence.toAdjunction_unit, Equivalence.symm_unit,
          CategoryTheory.Functor.map_id]
        have hEB : E_B.counitInv.app ((diagFree B x).obj K) = 𝟙 _ := rfl
        have hED : E_D.unit.app ((extend i).obj (E_B.symm.functor.obj ((diagFree B x).obj K))) = 𝟙 _ := rfl
        rw [hEB, hED]
        erw [Category.comp_id, (restrict i).map_id, Category.comp_id, Category.id_comp]
        rfl
      rw [h2, h1, Category.assoc]
      congr 1
      change EnrichedFunctorCategory.component
        (E_B.functor.map ((extendAdjunction i).unit.app _ ≫
          (restrict i).map (E_D.inverse.map ((diagExtFreeIso i x).hom.app K)))) (op x) = _
      rw [simplicialPresheafDiagramEquiv_functor_map_component, component_comp, restrict_component,
        simplicialPresheafDiagramEquiv_inverse_map_component,
        simplicialPresheafDiagramEquiv_functor_map_component]
      rfl
    rw [hlhs_eq, hgen, hD_eq]
  have hy := congrArg (fun k ↦ EnrichedFunctorCategory.component k (op y)) hcomp_eq
  rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents] at hy
  have hlhs_y : EnrichedFunctorCategory.component lhs (op y) =
      (diagUnitAt i y).app ((diagFree B x).obj K) ≫
        EnrichedFunctorCategory.component ((diagExtFreeIso i x).hom.app K) (op (i.obj y)) := by
    dsimp only [lhs, diagUnitAt, E_B, E_D]
    change EnrichedFunctorCategory.component
      ((simplicialPresheafToDiagram B).map _) (op y) = _
    rw [simplicialPresheafToDiagram_map_component, component_comp, restrict_component]
    congr 1
    exact simplicialDiagramToPresheaf_map_component D ((diagExtFreeIso i x).hom.app K) (i.obj y)
  exact hlhs_y.symm.trans hy

private theorem anodyneExtensions_eq_llp_J_rlp :
    anodyneExtensions.{u} = SSet.modelCategoryQuillen.J.{u}.rlp.llp := by
  let := kanQuillenModelCategory.{u}
  rw [← SSet.modelCategoryQuillen.fibrations_eq, fibrations_llp]
  ext X Y f
  rw [anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences,
    mem_trivialCofibrations_iff, SSet.modelCategoryQuillen.cofibration_iff, weakEquivalence_iff]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- When `i : B ⟶ D` is homwise mono and homwise a geometric weak equivalence,
the unit `η_F : F ⟶ (restrict i).obj ((extend i).obj F)` is componentwise anodyne
(hence a projective weak equivalence) for every projectively cofibrant `F`. -/
theorem unit_anodyne_of_cofibrant_of_mono_hom (i : B ⟶ D)
    (hmono : ∀ x y : B, Mono (i.map x y))
    (hwe : ∀ x y : B, simplicialGeometricWeakEquivalences (i.map x y))
    [ModelCategory (SimplicialPresheafDiagram B)]
    (hC : cofibrations (SimplicialPresheafDiagram B) = projectiveCofibrations B)
    (F : SimplicialPresheafDiagram B) [IsCofibrant F] (y : B) :
    anodyneExtensions (component ((extendAdjunction i).unit.app F) y) := by
  let := kanQuillenModelCategory.{u}
  let E_B := simplicialPresheafDiagramEquiv B
  obtain ⟨MD, _, hCD, _, _, hCgen, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Bᵒᵖ)
  let : HasLimitsOfSize.{u, u} (DiagCat B) :=
    EnrichedFunctorCategory.hasLimitsOfSize_of_tensors simplicialEnrichedTensors.{u}
  let : HasLimitsOfSize.{0, 0} (DiagCat B) := hasLimitsOfSizeShrink.{0, 0, u, u} (DiagCat B)
  let : HasPullbacks (DiagCat B) := inferInstance
  let Q : MorphismProperty (DiagCat B) := fun U V g ↦
    ∃ (z : B) (X Y : SSet.{u}) (p : X ⟶ Y),
      SSet.modelCategoryQuillen.J.rlp p ∧
      Nonempty (Arrow.mk g ≅ Arrow.mk (pullbackCorner (diagEvalAdjunction B z)
        (diagExtEvalAdjunction i z) (diagUnitAt i z) p))
  have hgen : EnrichedFunctorCategory.evaluationGenerators
      (fun x : Bᵒᵖ ↦ simplicialEnrichedTensors.freeEvaluation x) SSet.modelCategoryQuillen.I ≤
      Q.llp := by
    rintro U V f ⟨⟨x, ⟨a, ha⟩⟩⟩ U' V' g ⟨z, X, Y, p, hp, ⟨eg⟩⟩
    rw [HasLiftingProperty.iff_of_arrow_iso_right _ eg]
    rw [← pushoutComparison_hasLiftingProperty_iff (diagEvalAdjunction B z)
      (diagExtEvalAdjunction i z) (diagUnitAt i z)]
    let x₀ := x.unop
    let P : (curriedTensor SSet.{u}).PushoutObjObj a.hom (i.map z x₀) :=
      Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) a.hom (i.map z x₀)
    have hP_anod : anodyneExtensions P.ι := by
      have ha_cof : Cofibration a.hom :=
        (SSet.modelCategoryQuillen.cofibration_iff _).2
          (SSet.modelCategoryQuillen.I_le_monomorphisms _ ha)
      have hi_cof : Cofibration (i.map z x₀) :=
        (SSet.modelCategoryQuillen.cofibration_iff _).2 (hmono z x₀)
      have hi_we : WeakEquivalence (i.map z x₀) :=
        (weakEquivalence_iff _).2 (hwe z x₀)
      have htc := (kanQuillen_cartesian_pushoutProduct P ha_cof hi_cof).2 (Or.inr hi_we)
      exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences P.ι).2
        ⟨(SSet.modelCategoryQuillen.cofibration_iff _).1 ((mem_trivialCofibrations_iff _).1 htc).1,
          (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 htc).2⟩
    let eiso (K : SSet.{u}) : (diagExtEval i z).obj ((diagFree B x₀).obj K) ≅
        K ⊗ (i.obj z ⟶[SSet.{u}] i.obj x₀) :=
      (diagEval D (i.obj z)).mapIso ((diagExtFreeIso i x₀).app K)
    have hnat_eiso : (diagExtEval i z).map ((diagFree B x₀).map a.hom) ≫ (eiso a.right).hom =
        (eiso a.left).hom ≫ (a.hom ▷ (i.obj z ⟶[SSet.{u}] i.obj x₀)) := by
      have hn := (diagExtFreeIso i x₀).hom.naturality a.hom
      have hc := congrArg (fun k ↦ EnrichedFunctorCategory.component k (op (i.obj z))) hn
      simp only [diagExtFree, Functor.comp_map, EnrichedFunctorCategory.component_comp,
        diagFree, EnrichedTensors.freeEvaluation_map_component] at hc
      have hcoef : (simplicialEnrichedTensors.tensorCoefficient
          (op (i.obj x₀) ⟶[SSet.{u}] op (i.obj z))).map a.hom =
          a.hom ▷ (i.obj z ⟶[SSet.{u}] i.obj x₀) :=
        simplicialEnrichedTensors_coefficientMap a.hom (i.obj z ⟶[SSet.{u}] i.obj x₀)
      rw [hcoef, simplicialPresheafDiagramEquiv_functor_map_component] at hc
      change (evalPresheaf D (i.obj z)).map
        ((extend i).map ((simplicialPresheafDiagramEquiv B).inverse.map ((diagFree B x₀).map a.hom))) ≫
        (eiso a.right).hom = _
      rw [evalPresheaf_map]
      exact hc
    have hunit_eiso (K : SSet.{u}) :
        (diagUnitAt i z).app ((diagFree B x₀).obj K) ≫ (eiso K).hom = K ◁ i.map z x₀ :=
      diagUnitAt_free i x₀ z K
    have hA_map : (diagEval B z).map ((diagFree B x₀).map a.hom) =
        a.hom ▷ (z ⟶[SSet.{u}] x₀) := by
      change EnrichedFunctorCategory.component
        ((simplicialEnrichedTensors.freeEvaluation (op x₀)).map a.hom) (op z) = _
      rw [EnrichedTensors.freeEvaluation_map_component]
      exact simplicialEnrichedTensors_coefficientMap a.hom (z ⟶[SSet.{u}] x₀)
    have hPushSq : IsPushout ((diagUnitAt i z).app ((diagFree B x₀).obj a.left))
        ((diagEval B z).map ((diagFree B x₀).map a.hom))
        ((eiso a.left).hom ≫ P.inr) P.inl := by
      have hcomm : (diagUnitAt i z).app ((diagFree B x₀).obj a.left) ≫
          ((eiso a.left).hom ≫ P.inr) =
          (diagEval B z).map ((diagFree B x₀).map a.hom) ≫ P.inl := by
        rw [← Category.assoc, hunit_eiso, hA_map]
        exact P.isPushout.w.symm
      refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
        (fun s ↦ P.isPushout.desc s.inr ((eiso a.left).inv ≫ s.inl) (by
          change (a.hom ▷ (z ⟶[SSet.{u}] x₀)) ≫ s.inr =
            (a.left ◁ i.map z x₀) ≫ (eiso a.left).inv ≫ s.inl
          rw [← hA_map, ← s.condition, ← hunit_eiso, Category.assoc, Iso.hom_inv_id_assoc]))
        (fun s ↦ by
          rw [Category.assoc, P.isPushout.inr_desc, Iso.hom_inv_id_assoc])
        (fun s ↦ P.isPushout.inl_desc _ _ _)
        (fun s m hm₁ hm₂ ↦ P.isPushout.hom_ext
          (by rw [P.isPushout.inl_desc]; exact hm₂)
          (by
            rw [P.isPushout.inr_desc]
            apply (cancel_epi (eiso a.left).hom).1
            rw [Iso.hom_inv_id_assoc, ← Category.assoc]
            exact hm₁)))
    let ePush : pushout ((diagUnitAt i z).app ((diagFree B x₀).obj a.left))
        ((diagEval B z).map ((diagFree B x₀).map a.hom)) ≅ P.pt :=
      (IsPushout.of_hasPushout _ _).isoIsPushout _ _ hPushSq
    let eArrow : Arrow.mk (pushoutComparison (diagUnitAt i z) ((diagFree B x₀).map a.hom)) ≅
        Arrow.mk P.ι :=
      Arrow.isoMk ePush (eiso a.right) (by
        apply pushout.hom_ext
        · change pushout.inl _ _ ≫ ePush.hom ≫ P.ι =
            pushout.inl _ _ ≫ pushoutComparison (diagUnitAt i z) _ ≫ (eiso a.right).hom
          rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, Category.assoc, P.inr_ι,
            ← Category.assoc, pushoutComparison, pushout.inl_desc]
          exact hnat_eiso.symm
        · change pushout.inr _ _ ≫ ePush.hom ≫ P.ι =
            pushout.inr _ _ ≫ pushoutComparison (diagUnitAt i z) _ ≫ (eiso a.right).hom
          rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, P.inl_ι,
            ← Category.assoc, pushoutComparison, pushout.inr_desc]
          exact (hunit_eiso a.right).symm)
    change HasLiftingProperty (pushoutComparison (diagUnitAt i z) ((diagFree B x₀).map a.hom)) p
    rw [HasLiftingProperty.iff_of_arrow_iso_left eArrow]
    exact (anodyneExtensions_eq_llp_J_rlp ▸ hP_anod) p hp
  have hQ_all : letI := MD; cofibrations (DiagCat B) ≤ Q.llp := by
    let := MD
    rw [hCgen]
    exact (weakSaturation_le_llp_rlp _).trans (antitone_llp ((le_llp_iff_le_rlp _ _).1 hgen))
  let FD : DiagCat B := E_B.functor.obj F
  have hFD_cof : letI := MD; cofibrations (DiagCat B) (initial.to FD) := by
    let := MD
    have hF_cof : projectiveCofibrations B (initial.to F) :=
      hC ▸ (cofibration_iff _).1 (inferInstance : Cofibration (initial.to F))
    rw [hCD]
    let : PreservesColimit (Functor.empty.{0} (SimplicialPresheafDiagram B)) E_B.functor :=
      E_B.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
    have hInit : IsInitial (E_B.functor.obj (⊥_ (SimplicialPresheafDiagram B))) :=
      initialIsInitial.isInitialObj E_B.functor _
    have eInit : Arrow.mk (initial.to FD) ≅ Arrow.mk (E_B.functor.map (initial.to F)) :=
      Arrow.isoMk (initialIsInitial.uniqueUpToIso hInit) (Iso.refl _)
        (initialIsInitial.hom_ext _ _)
    rw [EnrichedFunctorCategory.projectiveCofibrations,
      (EnrichedFunctorCategory.projectiveFibrations ⊓
        EnrichedFunctorCategory.diagramWeakEquivalences).llp.arrow_mk_iso_iff eInit]
    intro X Y p hp
    have hp' : projectiveTrivialFibrations B (E_B.inverse.map p) := by
      rw [projectiveTrivialFibrations_eq_inf]
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · have hx := hp.1 (op x)
        rw [SSet.modelCategoryQuillen.fibrations_eq] at hx
        have eq := simplicialPresheafDiagramEquiv_inverse_map_component B p x
        exact eq.symm ▸ hx
      · have hx := hp.2 (op x)
        have eq := simplicialPresheafDiagramEquiv_inverse_map_component B p x
        exact eq.symm ▸ hx
    let := hF_cof (E_B.inverse.map p) hp'
    exact (HasLiftingProperty.iff_of_arrow_iso_right (E_B.functor.map (initial.to F))
      (Arrow.isoOfNatIso E_B.counitIso (Arrow.mk p))).1
        (hasLiftingProperty_map_of_equivalence E_B (initial.to F) (E_B.inverse.map p))
  rw [anodyneExtensions_eq_llp_J_rlp]
  intro X Y p hp
  have hlift := hQ_all _ hFD_cof _ ⟨y, X, Y, p, hp, ⟨Iso.refl _⟩⟩
  rw [← pushoutComparison_hasLiftingProperty_iff (diagEvalAdjunction B y)
    (diagExtEvalAdjunction i y) (diagUnitAt i y)] at hlift
  let : PreservesColimit (Functor.empty.{0} (DiagCat B)) (diagEval B y) :=
    (diagEvalAdjunction B y).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  let : PreservesColimit (Functor.empty.{0} (DiagCat B)) (diagExtEval i y) :=
    (diagExtEvalAdjunction i y).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  have hInitA : IsInitial ((diagEval B y).obj (⊥_ (DiagCat B))) :=
    initialIsInitial.isInitialObj (diagEval B y) _
  have hInitB : IsInitial ((diagExtEval i y).obj (⊥_ (DiagCat B))) :=
    initialIsInitial.isInitialObj (diagExtEval i y) _
  have hSq : IsPushout ((diagUnitAt i y).app (⊥_ (DiagCat B)))
      ((diagEval B y).map (initial.to FD))
      (hInitB.to _) (𝟙 ((diagEval B y).obj FD)) := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (hInitA.hom_ext _ _)
      (fun s ↦ s.inr) (fun s ↦ hInitB.hom_ext _ _) (fun _ ↦ Category.id_comp _)
      (fun _ _ _ hm ↦ by simpa using hm))
  let eP : pushout ((diagUnitAt i y).app (⊥_ (DiagCat B))) ((diagEval B y).map (initial.to FD)) ≅
      (diagEval B y).obj FD :=
    (IsPushout.of_hasPushout _ _).isoIsPushout _ _ hSq
  have eUnit : Arrow.mk (pushoutComparison (diagUnitAt i y) (initial.to FD)) ≅
      Arrow.mk ((diagUnitAt i y).app FD) :=
    Arrow.isoMk eP (Iso.refl _) (by
      apply pushout.hom_ext
      · exact hInitB.hom_ext _ _
      · change pushout.inr _ _ ≫ eP.hom ≫ (diagUnitAt i y).app FD =
          pushout.inr _ _ ≫ pushoutComparison (diagUnitAt i y) (initial.to FD) ≫ 𝟙 _
        rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, Category.id_comp,
          ← Category.assoc, pushoutComparison, pushout.inr_desc, Category.comp_id])
  exact (HasLiftingProperty.iff_of_arrow_iso_left eUnit p).1 hlift

/-- Case `(*)` of HTT Proposition A.3.3.8: if `i : B ⟶ D` is a geometric equivalence that is
homwise monomorphic, then `extendAdjunction i` satisfies `WeakEquivalenceCriterion`. -/
theorem extendAdjunction_weakEquivalenceCriterion_of_mono_hom (i : B ⟶ D)
    (hi : SimplicialFunctor.IsGeometricEquivalence i)
    (hmono : ∀ x y : B, Mono (i.map x y))
    [ModelCategory (SimplicialPresheafDiagram B)] [ModelCategory (SimplicialPresheafDiagram D)]
    (hCB : cofibrations (SimplicialPresheafDiagram B) = projectiveCofibrations B)
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) = projectiveFibrations B)
    (hWD : weakEquivalences (SimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hFD : fibrations (SimplicialPresheafDiagram D) = projectiveFibrations D) :
    (isQuillenAdjunction_extendAdjunction i hWB hFB hWD hFD).WeakEquivalenceCriterion := by
  have hi_iff := (SimplicialFunctor.isGeometricEquivalence_iff i).1 hi
  have hwe : ∀ x y : B, simplicialGeometricWeakEquivalences (i.map x y) := fun x y ↦
    (simplicialGeometricWeakEquivalences_iff_isIso_L _).2
      ((SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory i).1 hi_iff.1 x y)
  intro F G _ _ f
  let g := ((extendAdjunction i).homEquiv F G).symm f
  have hf_eq : f = (extendAdjunction i).unit.app F ≫ (restrict i).map g := by
    have h := ((extendAdjunction i).homEquiv F G).apply_symm_apply f
    rw [Adjunction.homEquiv_unit] at h
    exact h.symm
  have hη : WeakEquivalence ((extendAdjunction i).unit.app F) := by
    rw [weakEquivalence_iff, hWB]
    intro y
    exact ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (unit_anodyne_of_cofibrant_of_mono_hom i hmono hwe hCB F y)).2
  have hstep : WeakEquivalence f ↔ WeakEquivalence ((restrict i).map g) := by
    rw [hf_eq, weakEquivalence_precomp_iff ((extendAdjunction i).unit.app F) ((restrict i).map g)]
  rw [hstep, weakEquivalence_iff, hWB, weakEquivalence_iff, hWD]
  exact restrict_projectiveWeakEquivalences_iff i hi_iff.2 g

end MonoHomCase

/-! ## Step C: Arbitrary geometric equivalences (HTT Proposition A.3.3.8 for `SSet`) -/

section GeneralCase

variable {B D E : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false in
private def restrictCompHom (f : B ⟶ D) (g : D ⟶ E) (F : SimplicialPresheafDiagram E) :
    (restrict (f ≫ g)).obj F ⟶ (restrict g ⋙ restrict f).obj F :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    dsimp only [Functor.comp_obj]
    rw [restrict_action, restrict_action, restrictionAction, restrictionAction,
      restrict_action, restrictionAction]
    change ((f.map x y ≫ g.map (f.obj x) (f.obj y)) ▷ _) ≫ _ =
      (f.map x y ▷ _) ≫ (g.map (f.obj x) (f.obj y) ▷ _) ≫ _
    rw [MonoidalCategory.comp_whiskerRight_assoc]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private def restrictCompInv (f : B ⟶ D) (g : D ⟶ E) (F : SimplicialPresheafDiagram E) :
    (restrict g ⋙ restrict f).obj F ⟶ (restrict (f ≫ g)).obj F :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    dsimp only [Functor.comp_obj]
    rw [restrict_action, restrict_action, restrictionAction, restrictionAction,
      restrict_action, restrictionAction]
    change (f.map x y ▷ _) ≫ (g.map (f.obj x) (f.obj y) ▷ _) ≫ _ =
      ((f.map x y ≫ g.map (f.obj x) (f.obj y)) ▷ _) ≫ _
    rw [MonoidalCategory.comp_whiskerRight_assoc]
    rfl)

private theorem restrictCompHom_component (f : B ⟶ D) (g : D ⟶ E) (F : SimplicialPresheafDiagram E)
    (x : B) : component (restrictCompHom f g F) x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrictCompInv_component (f : B ⟶ D) (g : D ⟶ E) (F : SimplicialPresheafDiagram E)
    (x : B) : component (restrictCompInv f g F) x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism `restrict (f ≫ g) ≅ restrict g ⋙ restrict f`. -/
private def restrictCompIso (f : B ⟶ D) (g : D ⟶ E) :
    restrict (f ≫ g) ≅ restrict g ⋙ restrict f :=
  NatIso.ofComponents (fun F ↦
    { hom := restrictCompHom f g F
      inv := restrictCompInv f g F
      hom_inv_id := by
        apply hom_ext; intro x
        rw [component_comp, component_id, restrictCompHom_component, restrictCompInv_component]
        exact Category.id_comp _
      inv_hom_id := by
        apply hom_ext; intro x
        rw [component_comp, component_id, restrictCompInv_component, restrictCompHom_component]
        exact Category.id_comp _ })
    (fun {F G} a ↦ by
      apply hom_ext; intro x
      rw [component_comp, component_comp, restrict_component, Functor.comp_map,
        restrict_component, restrict_component, restrictCompHom_component,
        restrictCompHom_component]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

set_option backward.isDefEq.respectTransparency false in
private def restrictIdHom (B : SmallSimplicialCategory.{u}) (F : SimplicialPresheafDiagram B) :
    (restrict (𝟙 B)).obj F ⟶ (𝟭 (SimplicialPresheafDiagram B)).obj F :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
      restrict_action, restrictionAction]
    change (𝟙 _ ▷ _) ≫ _ = _
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private def restrictIdInv (B : SmallSimplicialCategory.{u}) (F : SimplicialPresheafDiagram B) :
    (𝟭 (SimplicialPresheafDiagram B)).obj F ⟶ (restrict (𝟙 B)).obj F :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
      restrict_action, restrictionAction]
    change _ = (𝟙 _ ▷ _) ≫ _
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    rfl)

private theorem restrictIdHom_component (B : SmallSimplicialCategory.{u})
    (F : SimplicialPresheafDiagram B) (x : B) :
    component (restrictIdHom B F) x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrictIdInv_component (B : SmallSimplicialCategory.{u})
    (F : SimplicialPresheafDiagram B) (x : B) :
    component (restrictIdInv B F) x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism `restrict (𝟙 B) ≅ 𝟭 (SimplicialPresheafDiagram B)`. -/
private def restrictIdIso (B : SmallSimplicialCategory.{u}) :
    restrict (𝟙 B) ≅ 𝟭 (SimplicialPresheafDiagram B) :=
  NatIso.ofComponents (fun F ↦
    { hom := restrictIdHom B F
      inv := restrictIdInv B F
      hom_inv_id := by
        apply hom_ext; intro x
        rw [component_comp, component_id, restrictIdHom_component, restrictIdInv_component]
        exact Category.id_comp _
      inv_hom_id := by
        apply hom_ext; intro x
        rw [component_comp, component_id, restrictIdInv_component, restrictIdHom_component]
        exact Category.id_comp _ })
    (fun {F G} a ↦ by
      apply hom_ext; intro x
      rw [component_comp, component_comp, restrict_component, Functor.id_map,
        restrictIdHom_component, restrictIdHom_component]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Constant simplicial functor `D ⟶ E` sending every object to `e₀` and every hom to `eId e₀`. -/
private def constSimplicialFunctor (D : SmallSimplicialCategory.{u}) {E : SmallSimplicialCategory.{u}}
    (e₀ : E) : D ⟶ E where
  obj _ := e₀
  map _ _ := toUnit _ ≫ eId SSet.{u} e₀
  map_id x := by
    rw [← Category.assoc]
    have h : eId SSet.{u} x ≫ toUnit _ = 𝟙 (𝟙_ SSet.{u}) := toUnit_unique _ _
    rw [h, Category.id_comp]
  map_comp x y z := by
    rw [← Category.assoc]
    have h1 : eComp SSet.{u} x y z ≫ toUnit _ =
        (toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{u})).hom := toUnit_unique _ _
    rw [h1, Category.assoc]
    have h2 : (λ_ (𝟙_ SSet.{u})).hom ≫ eId SSet.{u} e₀ =
        (eId SSet.{u} e₀ ⊗ₘ eId SSet.{u} e₀) ≫ eComp SSet.{u} e₀ e₀ e₀ := by
      rw [tensorHom_def, Category.assoc]
      have hid : ((e₀ ⟶[SSet.{u}] e₀) ◁ eId SSet.{u} e₀) ≫ eComp SSet.{u} e₀ e₀ e₀ =
          (ρ_ (e₀ ⟶[SSet.{u}] e₀)).hom :=
        ((Iso.inv_comp_eq _).1 (e_comp_id SSet.{u} e₀ e₀)).trans (Category.comp_id _)
      rw [hid, MonoidalCategory.rightUnitor_naturality, MonoidalCategory.unitors_equal]
    rw [h2, ← tensorHom_comp_tensorHom_assoc]

/-- The unique simplicial functor to the point simplicial category `EnrichedModel.point SSet.{u}`. -/
private def toPointSimplicial (B : SmallSimplicialCategory.{u}) :
    B ⟶ EnrichedModel.point SSet.{u} where
  obj _ := PUnit.unit
  map _ _ := toUnit _
  map_id _ := toUnit_unique _ _
  map_comp _ _ _ := toUnit_unique _ _

/-- Factor any small simplicial category `B` as `B --j--> E --p--> point SSet` where `j` is
homwise monomorphic and every hom object of `E` is weakly contractible. -/
private theorem exists_homwiseMono_contractible_factorization (B : SmallSimplicialCategory.{u}) :
    ∃ (E : SmallSimplicialCategory.{u}) (j : B ⟶ E),
      (∀ x y : B, Mono (j.map x y)) ∧
      (∀ x y : E, simplicialGeometricWeakEquivalences (toUnit (x ⟶[SSet.{u}] y))) := by
  let := kanQuillenModelCategory.{u}
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : ∀ K : SSet.{u}, PreservesColimitsOfSize.{u, u} (tensorLeft K) :=
    fun K ↦ (kanQuillen_cartesian_monoidal_model.2.1 K)
  let : ∀ K : SSet.{u}, PreservesColimitsOfSize.{u, u} (tensorRight K) :=
    fun K ↦ (kanQuillen_cartesian_monoidal_model.2.2.1 K)
  let : IsLocallyPresentable.{u} (SmallSimplicialCategory.{u}) :=
    EnrichedModel.EnrichedCocompleteness.locallyPresentable
  let S := EnrichedModel.sourceCofibrationGenerators (V := SSet.{u})
    (fun n : ULift.{u} ℕ ↦ (boundary n.down).ι)
  let : IsSmall.{u} S := EnrichedModel.enrichedGenerators_small _ _ _
  let : HasFunctorialFactorization (weakSaturation.{u} S) S.rlp :=
    hasFunctorialFactorization_smallObject S
  let fac := MorphismProperty.factorizationData (weakSaturation.{u} S) S.rlp
    (toPointSimplicial B)
  have hgen : weakSaturation.{u} (ofHoms (fun n : ULift.{u} ℕ ↦ (boundary n.down).ι)) =
      cofibrations SSet.{u} := by
    have hof : ofHoms (fun n : ULift.{u} ℕ ↦ (boundary n.down).ι) =
        SSet.modelCategoryQuillen.I.{u} := by
      ext X Y f
      constructor
      · rintro ⟨⟨n⟩⟩
        exact ofHoms.mk n
      · rintro ⟨n⟩
        exact ofHoms.mk (ULift.up n)
    let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
    rw [hof, weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
      rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
    rw [hI, trivialFibrations_llp]
  have allCof : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact (initialIsInitial (C := SSet.{u})).mono_from (initial.to K)
  have prodCof : ∀ P Q : Arrow SSet.{u},
      Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom := fun P Q hP hQ ↦
    (kanQuillen_cartesian_pushoutProduct
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) P.hom Q.hom) hP hQ).1
  refine ⟨fac.Z, fac.i, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact (SSet.modelCategoryQuillen.cofibration_iff _).1
      (EnrichedModel.cofibration_hom_of_weakSaturation allCof prodCof _ hgen fac.hi x y)
  · have hrlp : (monomorphisms SSet.{u}).rlp (fac.p.map x y) := by
      rw [SSet.rlp_monomorphisms]
      intro U V g hg
      obtain ⟨n⟩ := hg
      have hwalk : HasLiftingProperty (EnrichedModel.walkingArrowMap (boundary n).ι) fac.p :=
        fac.hp _ (ofHoms.mk (some (ULift.up n)))
      exact EnrichedModel.lifts_on_hom_of_lifts_walkingArrow fac.p (boundary n).ι hwalk x y
    let : Fibration (fac.p.map x y) := (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hrlp)
    have hwe : simplicialGeometricWeakEquivalences (fac.p.map x y) :=
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hrlp
    have heq : toUnit (x ⟶[SSet.{u}] y) = fac.p.map x y := toUnit_unique _ _
    exact heq ▸ hwe

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition A.3.3.8 (simplicial case), weak-equivalence criterion.**
If `i : B ⟶ D` is an equivalence of small simplicial categories, then
`extendAdjunction i : extend i ⊣ restrict i` satisfies the Quillen weak-equivalence
criterion for the projective Kan–Quillen model structures. -/
theorem extendAdjunction_weakEquivalenceCriterion (i : B ⟶ D)
    (hi : SimplicialFunctor.IsGeometricEquivalence i)
    [ModelCategory (SimplicialPresheafDiagram B)] [ModelCategory (SimplicialPresheafDiagram D)]
    (hCB : cofibrations (SimplicialPresheafDiagram B) = projectiveCofibrations B)
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) = projectiveFibrations B)
    (hCD : cofibrations (SimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hWD : weakEquivalences (SimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hFD : fibrations (SimplicialPresheafDiagram D) = projectiveFibrations D) :
    (isQuillenAdjunction_extendAdjunction i hWB hFB hWD hFD).WeakEquivalenceCriterion := by
  by_cases hB : Nonempty B
  · obtain ⟨b₀⟩ := hB
    obtain ⟨E, j, hj_mono, hE_contr⟩ := exists_homwiseMono_contractible_factorization B
    let DE := SimplicialCategoryProduct.obj D E
    obtain ⟨MDE, hCDE, hWDE, hFDE⟩ := exists_projectiveModelCategory DE
    let := MDE
    let π₁ : DE ⟶ D := SimplicialCategoryProduct.π₁ D E
    let s : D ⟶ DE := SimplicialCategoryProduct.pair (𝟙 D) (constSimplicialFunctor D (j.obj b₀))
    let i' : B ⟶ DE := SimplicialCategoryProduct.pair i j
    -- 1. `π₁ : D × E ⟶ D` is a geometric equivalence.
    have hπ₁_ge : SimplicialFunctor.IsGeometricEquivalence π₁ := by
      rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
      refine ⟨(SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory π₁).2
        fun x y ↦ ?_, Functor.essSurj_of_surj fun d ↦ ⟨of.{u} (d, j.obj b₀), rfl⟩⟩
      apply (simplicialGeometricWeakEquivalences_iff_isIso_L _).1
      have hfst : π₁.map x y =
          (𝟙 (x.1 ⟶[SSet.{u}] y.1) ⊗ₘ toUnit (x.2 ⟶[SSet.{u}] y.2)) ≫
            (ρ_ (x.1 ⟶[SSet.{u}] y.1)).hom := by
        change fst _ _ = _
        apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨a, b⟩
        rfl
      rw [hfst]
      let W := simplicialGeometricWeakEquivalences.{u}
      let : W.HasTwoOutOfThreeProperty := by
        change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
        rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
        infer_instance
      exact W.comp_mem _ _
        (simplicialGeometricWeakEquivalences_tensor _ _ (W.of_isIso _) (hE_contr x.2 y.2))
        (W.of_isIso (ρ_ (x.1 ⟶[SSet.{u}] y.1)).hom)
    -- 2. `s : D ⟶ D × E` is a homwise mono geometric equivalence with `s ≫ π₁ = 𝟙 D`.
    have hsπ₁ : s ≫ π₁ = 𝟙 D := SimplicialCategoryProduct.pair_π₁ _ _
    have hs_ge : SimplicialFunctor.IsGeometricEquivalence s := by
      have h := SimplicialFunctor.postcomp_geometricEquivalence_iff s π₁ hπ₁_ge
      rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
      have hid : SimplicialFunctor.IsGeometricEquivalence (𝟙 D) := by
        rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
        refine ⟨(SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).2
          fun x y ↦ ?_, Functor.essSurj_of_surj fun d ↦ ⟨d, rfl⟩⟩
        change IsIso (toSimplicialGeometricHomotopyCategory.map (𝟙 (x ⟶[SSet.{u}] y)))
        rw [CategoryTheory.Functor.map_id]
        infer_instance
      have hid' := (SimplicialFunctor.isGeometricEquivalence_iff (𝟙 D)).1 hid
      rw [← hsπ₁] at hid'
      exact ⟨h.1.1 hid'.1, h.2.1 hid'.2⟩
    have hs_mono : ∀ x y : D, Mono (s.map x y) := fun x y ↦ by
      have h : s.map x y ≫ π₁.map (s.obj x) (s.obj y) = 𝟙 (x ⟶[SSet.{u}] y) :=
        lift_fst _ _
      exact mono_of_mono_fac h
    -- 3. `i' : B ⟶ D × E` is a homwise mono geometric equivalence with `i' ≫ π₁ = i`.
    have hi'π₁ : i' ≫ π₁ = i := SimplicialCategoryProduct.pair_π₁ _ _
    have hi'_ge : SimplicialFunctor.IsGeometricEquivalence i' := by
      have h := SimplicialFunctor.postcomp_geometricEquivalence_iff i' π₁ hπ₁_ge
      rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
      have hi' := (SimplicialFunctor.isGeometricEquivalence_iff i).1 hi
      rw [← hi'π₁] at hi'
      exact ⟨h.1.1 hi'.1, h.2.1 hi'.2⟩
    have hi'_mono : ∀ x y : B, Mono (i'.map x y) := fun x y ↦ by
      have h : i'.map x y ≫ (SimplicialCategoryProduct.π₂ D E).map (i'.obj x) (i'.obj y) =
          j.map x y := lift_snd _ _
      let : Mono (j.map x y) := hj_mono x y
      exact mono_of_mono_fac h
    -- 4. Apply Case `(*)` to `s` and `i'`, then cancel `s` and compose with `i'`.
    let qs := isQuillenAdjunction_extendAdjunction s hWD hFD hWDE hFDE
    let qπ₁ := isQuillenAdjunction_extendAdjunction π₁ hWDE hFDE hWD hFD
    let qi' := isQuillenAdjunction_extendAdjunction i' hWB hFB hWDE hFDE
    let qi := isQuillenAdjunction_extendAdjunction i hWB hFB hWD hFD
    have hqs : qs.WeakEquivalenceCriterion :=
      extendAdjunction_weakEquivalenceCriterion_of_mono_hom s hs_ge hs_mono
        hCD hWD hFD hWDE hFDE
    have hqi' : qi'.WeakEquivalenceCriterion :=
      extendAdjunction_weakEquivalenceCriterion_of_mono_hom i' hi'_ge hi'_mono
        hCB hWB hFB hWDE hFDE
    have hqid : (qs.comp qπ₁).WeakEquivalenceCriterion := by
      let qId : IsQuillenAdjunction (Adjunction.id (C := SimplicialPresheafDiagram D)) :=
        ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩
      have hId : qId.WeakEquivalenceCriterion := fun _ _ _ _ f ↦ by
        rw [Adjunction.homEquiv_counit]
        change WeakEquivalence f ↔ WeakEquivalence (f ≫ 𝟙 _)
        rw [Category.comp_id]
      have eR : restrict π₁ ⋙ restrict s ≅ 𝟭 (SimplicialPresheafDiagram D) :=
        (restrictCompIso s π₁).symm ≪≫ eqToIso (congrArg restrict hsπ₁) ≪≫ restrictIdIso D
      exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight (qs.comp qπ₁) qId eR).2 hId
    have hqπ₁ : qπ₁.WeakEquivalenceCriterion :=
      IsQuillenAdjunction.weakEquivalenceCriterion_of_comp_left qs qπ₁ hqs hqid
    have hqcomp : (qi'.comp qπ₁).WeakEquivalenceCriterion :=
      IsQuillenAdjunction.weakEquivalenceCriterion_comp qi' qπ₁ hqi' hqπ₁
    have eRi : restrict π₁ ⋙ restrict i' ≅ restrict i :=
      (restrictCompIso i' π₁).symm ≪≫ eqToIso (congrArg restrict hi'π₁)
    exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight (qi'.comp qπ₁) qi eRi).1 hqcomp
  · have hD : ¬ Nonempty D := fun ⟨d⟩ ↦ by
      have hess := ((SimplicialFunctor.isGeometricEquivalence_iff i).1 hi).2
      obtain ⟨x, _⟩ := hess.mem_essImage (of.{u} d)
      exact hB ⟨x⟩
    intro F G _ _ f
    rw [weakEquivalence_iff, hWB, weakEquivalence_iff, hWD]
    exact iff_of_true (fun x ↦ (hB ⟨x⟩).elim) (fun d ↦ (hD ⟨d⟩).elim)

/-- **HTT Proposition A.3.3.8 (simplicial case).**
If `i : B ⟶ D` is an equivalence of small simplicial categories, then enriched left Kan
extension and restriction form a Quillen equivalence for the projective Kan–Quillen model
structures on simplicial presheaves. -/
theorem isQuillenEquivalence_extendAdjunction (i : B ⟶ D)
    (hi : SimplicialFunctor.IsGeometricEquivalence i)
    [ModelCategory (SimplicialPresheafDiagram B)] [ModelCategory (SimplicialPresheafDiagram D)]
    (hCB : cofibrations (SimplicialPresheafDiagram B) = projectiveCofibrations B)
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) = projectiveFibrations B)
    (hCD : cofibrations (SimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hWD : weakEquivalences (SimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hFD : fibrations (SimplicialPresheafDiagram D) = projectiveFibrations D) :
    let q := isQuillenAdjunction_extendAdjunction i hWB hFB hWD hFD
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let q := isQuillenAdjunction_extendAdjunction i hWB hFB hWD hFD
  have h := q.left_isEquivalence_iff_criterion.2
    (extendAdjunction_weakEquivalenceCriterion i hi hCB hWB hFB hCD hWD hFD)
  exact ⟨h, q.left_isEquivalence_iff_right.1 h⟩

end GeneralCase

end SimplicialPresheafDiagram

end

end HigherToposTheory

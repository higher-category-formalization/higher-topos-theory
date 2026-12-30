module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetFinalTransport
import all HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter2.OvercategoryChange
import all HigherToposTheory.Chapter4.FatJoinProduct

/-!
# Target edge transport and Cartesian square comparison

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678).
This module supplies the general transport and comparison infrastructure for
moving the unconditional initial-chart restriction edge `L₀` across the single
retained Cartesian cylinder `(W, V)` into `fatHemisphereTargetInSlice e i` and
comparing the resulting base edge `k₁'` with `representedEdge M.restriction`:

1. `exists_fatBaseEdgeTransport` and `exists_fatConeEdgeTransport` transport a
   1-simplex of fat cones along a coherent isomorphism cylinder keeping its
   `δ 1` start cylinder fixed.
2. `exists_relativeDeformationRetraction` constructs a strict retraction and
   relative coherent isomorphism cylinder for any categorical trivial
   cofibration between quasicategories (applied to `fatBoundaryBaseMap e`).
3. `exists_fatTargetEdgeTransport` transports `L₀` along `(W, V, A_res, B_res)`
   to an edge `L₁` in `fatHemisphereTargetInSlice e i` over an edge `k₁' : Edge a b'`
   with a coherent base homotopy `H_base` from `v₁_edge` to `k₁' ≫ fatBoundaryBaseMap e`
   fixing `a`, and transfers finality from `stdSimplex.δ 0 ≫ L₀` to
   `w_b'.left ≫ fatTargetUnbased e i`.
4. `exists_edgeComparison_of_cartesianSquare` compares two squares in an inner
   fibration `p : E ⟶ Δ[1]` over `snd Δ[1] Δ[1]` with matching `left` edge,
   homotopic `top` edges in `E₁`, and `p`-Cartesian `right` edges, producing
   an isomorphism `φ` in `HomotopyCategory E₀` with `[b₁] ≫ φ.hom = [b₂]`.
5. `exists_originalHemisphereBoundaryAssembly_of_shiftedRestrictionEdge` turns
   `(w_b', hw_b', k₁', L₁, φ)` into the full boundary assembly and lower marked
   restriction equality for arbitrary degree `i : ℕ` without terminality.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section FatEdgeTransport

private abbrev ePt := (Δ[0] : SSet.{u})
private abbrev eEdge := (Δ[1] : SSet.{u})
private abbrev eInt := SSet.coherentIso.{u}

/-- Transport a 1-simplex of fat cones `V₀_edge : fatJoin Δ[1] Δ[1] ⟶ C` along
a moving `δ 1`-endpoint cone cylinder `V : fatJoin Δ[0] Δ[1] ⊗ coherentIso ⟶ C`
over `W : Δ[1] ⊗ coherentIso ⟶ C`. -/
theorem exists_fatBaseEdgeTransport {C : SSet.{u}} [C.Quasicategory]
    (W : eEdge.{u} ⊗ eInt.{u} ⟶ C)
    (V : fatJoin ePt.{u} eEdge.{u} ⊗ eInt.{u} ⟶ C)
    (V₀_edge : fatJoin eEdge.{u} eEdge.{u} ⟶ C)
    (hVbase : (fatJoinInr ePt.{u} eEdge.{u} ▷ eInt.{u}) ≫ V = W)
    (hV₀ : transportEnd (fatJoin ePt.{u} eEdge.{u}) SSet.coherentIso.x₀ ≫ V =
      fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u}) ≫ V₀_edge) :
    ∃ V_edge : fatJoin eEdge.{u} eEdge.{u} ⊗ eInt.{u} ⟶ C,
      transportEnd (fatJoin eEdge.{u} eEdge.{u}) SSet.coherentIso.x₀ ≫ V_edge = V₀_edge ∧
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u}) ▷ eInt.{u}) ≫ V_edge = V ∧
      (fatJoinInr eEdge.{u} eEdge.{u} ▷ eInt.{u}) ≫ V_edge = W := by
  let m : fatJoin ePt.{u} eEdge.{u} ⟶ fatJoin eEdge.{u} eEdge.{u} :=
    fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u})
  let : Mono m := mono_fatJoin_map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u})
  let t : ePt.{u} ⟶ eInt.{u} := SSet.const SSet.coherentIso.x₀
  let : Mono t := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have ht : categoricalEquivalences t := by
    change categoricalEquivalences (SSet.const SSet.coherentIso.x₀ : ePt.{u} ⟶ eInt.{u})
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact SSet.coherentIso.categoricalEquivalence_sourceInclusion
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) m t
  have end_tensor (M : SSet.{u}) : M ◁ t = fst M ePt.{u} ≫ transportEnd M SSet.coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [t, SSet.comp_const]
  have htop : (m ▷ ePt.{u}) ≫ fst (fatJoin eEdge.{u} eEdge.{u}) ePt.{u} ≫ V₀_edge =
      (fatJoin ePt.{u} eEdge.{u} ◁ t) ≫ V := by
    rw [whiskerRight_fst_assoc, end_tensor, Category.assoc, hV₀]
  let sq : CommSq (P.isPushout.desc (fst (fatJoin eEdge.{u} eEdge.{u}) ePt.{u} ≫ V₀_edge) V htop) P.ι
      (terminal.from C) (terminal.from (fatJoin eEdge.{u} eEdge.{u} ⊗ eInt.{u})) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    P.ι (categoricalAnodyneExtensions_pushoutObjObjι P (Or.inr ht))).sq_hasLift sq
  have p₁ : P.inl ≫ P.ι = fatJoin eEdge.{u} eEdge.{u} ◁ t := P.inl_ι
  have p₂ : P.inr ≫ P.ι = m ▷ eInt.{u} := P.inr_ι
  have hl : (fatJoin eEdge.{u} eEdge.{u} ◁ t) ≫ sq.lift =
      fst (fatJoin eEdge.{u} eEdge.{u}) ePt.{u} ≫ V₀_edge := by
    rw [← p₁, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hr : (m ▷ eInt.{u}) ≫ sq.lift = V := by
    rw [← p₂, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨sq.lift, ?_, hr, ?_⟩
  · let s := lift (𝟙 (fatJoin eEdge.{u} eEdge.{u})) (SSet.stdSimplex.isTerminalObj₀.from _)
    have he : s ≫ (fatJoin eEdge.{u} eEdge.{u} ◁ t) =
        transportEnd (fatJoin eEdge.{u} eEdge.{u}) SSet.coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, t, SSet.comp_const]
    rw [← he, Category.assoc, hl, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · have hinr : fatJoinInr eEdge.{u} eEdge.{u} = fatJoinInr ePt.{u} eEdge.{u} ≫ m := by
      dsimp only [m]
      rw [fatJoin.inr_map, Category.id_comp]
    rw [hinr, comp_whiskerRight_assoc, hr, hVbase]

set_option maxHeartbeats 1200000 in
/-- Transport a 1-simplex of fat cones `cone₀ : fatJoin Δ[1] K ⟶ C` along a
moving subcone `subcone : fatJoin Δ[1] A ⊗ coherentIso ⟶ C` while keeping the
`δ 1` starting cylinder `startCyl : fatJoin Δ[0] K ⊗ coherentIso ⟶ C` strictly
fixed. -/
theorem exists_fatConeEdgeTransport {C A K : SSet.{u}} [C.Quasicategory]
    (j : A ⟶ K) [Mono j]
    (cone₀ : fatJoin eEdge.{u} K ⟶ C)
    (subcone : fatJoin eEdge.{u} A ⊗ eInt.{u} ⟶ C)
    (startCyl : fatJoin ePt.{u} K ⊗ eInt.{u} ⟶ C)
    (hs₀ : transportEnd (fatJoin eEdge.{u} A) SSet.coherentIso.x₀ ≫ subcone =
      fatJoin.map (𝟙 eEdge.{u}) j ≫ cone₀)
    (he₀ : transportEnd (fatJoin ePt.{u} K) SSet.coherentIso.x₀ ≫ startCyl =
      fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 K) ≫ cone₀)
    (hcompat : (fatJoin.map (𝟙 ePt.{u}) j ▷ eInt.{u}) ≫ startCyl =
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 A) ▷ eInt.{u}) ≫ subcone) :
    ∃ Φ : fatJoin eEdge.{u} K ⊗ eInt.{u} ⟶ C,
      transportEnd (fatJoin eEdge.{u} K) SSet.coherentIso.x₀ ≫ Φ = cone₀ ∧
      (fatJoin.map (𝟙 eEdge.{u}) j ▷ eInt.{u}) ≫ Φ = subcone ∧
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 K) ▷ eInt.{u}) ≫ Φ = startCyl := by
  let k : ePt.{u} ⟶ eEdge.{u} := stdSimplex.δ (1 : Fin 2)
  let a := fatJoin.map k (𝟙 A)
  let b := fatJoin.map (𝟙 ePt.{u}) j
  let W := pushout a b
  let w : W ⟶ fatJoin eEdge.{u} K := fatJoinPushoutMap k j
  let : Mono w := mono_fatJoinPushoutMap k j
  let Q : IsPushout (a ▷ eInt.{u}) (b ▷ eInt.{u})
      (pushout.inl a b ▷ eInt.{u}) (pushout.inr a b ▷ eInt.{u}) :=
    (tensorRight eInt.{u}).map_isPushout (IsPushout.of_hasPushout a b)
  let D := Q.desc subcone startCyl hcompat.symm
  let X := fatJoin eEdge.{u} K
  have h₁ : pushout.inl a b ≫ w = fatJoin.map (𝟙 eEdge.{u}) j := pushout.inl_desc _ _ _
  have h₂ : pushout.inr a b ≫ w = fatJoin.map k (𝟙 K) := pushout.inr_desc _ _ _
  let t : ePt.{u} ⟶ eInt.{u} := SSet.const SSet.coherentIso.x₀
  let : Mono t := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have ht : categoricalEquivalences t := by
    change categoricalEquivalences (SSet.const SSet.coherentIso.x₀ : ePt.{u} ⟶ eInt.{u})
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact SSet.coherentIso.categoricalEquivalence_sourceInclusion
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) w t
  have end_tensor (M : SSet.{u}) : M ◁ t = fst M ePt.{u} ≫ transportEnd M SSet.coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [t, SSet.comp_const]
  have htop : (w ▷ ePt.{u}) ≫ fst X ePt.{u} ≫ cone₀ = (W ◁ t) ≫ D := by
    let Q₀ : IsPushout (a ▷ ePt.{u}) (b ▷ ePt.{u})
        (pushout.inl a b ▷ ePt.{u}) (pushout.inr a b ▷ ePt.{u}) :=
      (tensorRight ePt.{u}).map_isPushout (IsPushout.of_hasPushout a b)
    apply Q₀.hom_ext
    · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc _ w, h₁,
        ← whisker_exchange_assoc, Q.inl_desc, end_tensor, Category.assoc, hs₀]
    · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc _ w, h₂,
        ← whisker_exchange_assoc, Q.inr_desc, end_tensor, Category.assoc, he₀]
  let sq : CommSq (P.isPushout.desc (fst X ePt.{u} ≫ cone₀) D htop) P.ι
      (terminal.from C) (terminal.from (X ⊗ eInt.{u})) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    P.ι (categoricalAnodyneExtensions_pushoutObjObjι P (Or.inr ht))).sq_hasLift sq
  have p₁ : P.inl ≫ P.ι = X ◁ t := P.inl_ι
  have p₂ : P.inr ≫ P.ι = w ▷ eInt.{u} := P.inr_ι
  have hl : (X ◁ t) ≫ sq.lift = fst X ePt.{u} ≫ cone₀ := by
    rw [← p₁, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hr : (w ▷ eInt.{u}) ≫ sq.lift = D := by
    rw [← p₂, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · let s := lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
    have he : s ≫ (X ◁ t) = transportEnd X SSet.coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, t, SSet.comp_const]
    rw [← he, Category.assoc, hl, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [← h₁, comp_whiskerRight_assoc, hr, Q.inl_desc]
  · rw [← h₂, comp_whiskerRight_assoc, hr, Q.inr_desc]

private def edgeOfMap {X : SSet.{u}} {a b : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hsrc : stdSimplex.δ (1 : Fin 2) ≫ f = pointClass a)
    (htgt : stdSimplex.δ (0 : Fin 2) ≫ f = pointClass b) : Edge a b where
  edge := SSet.yonedaEquiv f
  src_eq := by
    change X.δ (1 : Fin 2) (SSet.yonedaEquiv f) = a
    rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, SSet.yonedaEquiv_const]
  tgt_eq := by
    change X.δ (0 : Fin 2) (SSet.yonedaEquiv f) = b
    rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, SSet.yonedaEquiv_const]

private theorem edgeOfMap_edge {X : SSet.{u}} {a b : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hsrc : stdSimplex.δ (1 : Fin 2) ≫ f = pointClass a)
    (htgt : stdSimplex.δ (0 : Fin 2) ≫ f = pointClass b) :
    SSet.yonedaEquiv.symm (edgeOfMap f hsrc htgt).edge = f :=
  SSet.yonedaEquiv.symm_apply_apply f

/-- Every categorical trivial cofibration `i : X ⟶ Y` between quasicategories
admits a strict retraction `ρ : Y ⟶ X` (`i ≫ ρ = 𝟙 X`) and a relative coherent
isomorphism deformation retraction `H_ret : Y ⊗ coherentIso ⟶ Y` from `𝟙 Y`
to `ρ ≫ i` that is constant on `X`. -/
theorem exists_relativeDeformationRetraction {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    (i : X ⟶ Y) [Mono i] (hi : categoricalEquivalences i) :
    ∃ (ρ : Y ⟶ X) (H_ret : Y ⊗ eInt.{u} ⟶ Y),
      i ≫ ρ = 𝟙 X ∧
      transportEnd Y SSet.coherentIso.x₀ ≫ H_ret = 𝟙 Y ∧
      transportEnd Y SSet.coherentIso.x₁ ≫ H_ret = ρ ≫ i ∧
      (i ▷ eInt.{u}) ≫ H_ret = fst X eInt.{u} ≫ i := by
  let sqρ : CommSq (𝟙 X) i (terminal.from X) (terminal.from Y) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sqρ.HasLift :=
    (((quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance)
      i ⟨inferInstance, hi⟩).sq_hasLift sqρ
  let ρ : Y ⟶ X := sqρ.lift
  have hρ : i ≫ ρ = 𝟙 X := sqρ.fac_left
  let k : twoPoints.{u} ⟶ eInt.{u} := coherentEndpoints.{u}
  let : Mono k := coherentEndpoints_mono
  let endsY : Y ⊗ twoPoints.{u} ⟶ Y :=
    { app d := ↾fun p => if p.2.down then (ρ ≫ i).app d p.1 else p.1
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨y, ⟨b⟩⟩
        cases b
        · rfl
        · exact ConcreteCategory.congr_hom ((ρ ≫ i).naturality φ) y }
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i k
  have htop : (i ▷ twoPoints.{u}) ≫ endsY = (X ◁ k) ≫ (fst X eInt.{u} ≫ i) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨b⟩⟩
    cases b
    · rfl
    · change (ρ ≫ i).app d (i.app d x) = i.app d x
      have h : i ≫ ρ ≫ i = i := by rw [← Category.assoc, hρ, Category.id_comp]
      exact ConcreteCategory.congr_hom (congr_app h d) x
  let sq : CommSq (IsPushout.desc P.isPushout endsY (fst X eInt.{u} ≫ i) htop) P.ι
      (terminal.from Y) (terminal.from (Y ⊗ eInt.{u})) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift :=
    (((quasicategory_iff_categoricalFibrations_terminal_from Y).1 inferInstance)
      P.ι (categoricalAnodyneExtensions_pushoutObjObjι P (Or.inl hi))).sq_hasLift sq
  have p₁ : P.inl ≫ P.ι = Y ◁ k := P.inl_ι
  have p₂ : P.inr ≫ P.ι = i ▷ eInt.{u} := P.inr_ι
  have hr : (Y ◁ k) ≫ sq.lift = endsY := by
    rw [← p₁, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hl : (i ▷ eInt.{u}) ≫ sq.lift = fst X eInt.{u} ≫ i := by
    rw [← p₂, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨ρ, sq.lift, hρ, ?_, ?_, hl⟩
  · let s₀ : Y ⟶ Y ⊗ twoPoints.{u} :=
      { app d := ↾fun y => (y, ULift.up false)
        naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro y; rfl }
    have h0 : s₀ ≫ (Y ◁ k) = transportEnd Y SSet.coherentIso.x₀ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y; rfl
    rw [← h0, Category.assoc, hr]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y; rfl
  · let s₁ : Y ⟶ Y ⊗ twoPoints.{u} :=
      { app d := ↾fun y => (y, ULift.up true)
        naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro y; rfl }
    have h1 : s₁ ≫ (Y ◁ k) = transportEnd Y SSet.coherentIso.x₁ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y; rfl
    rw [← h1, Category.assoc, hr]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y; rfl

private theorem fatJoinTensorComparison_switch {K₁ K₂ : SSet.{u}} (m : K₁ ⟶ K₂) :
    (fatJoin.map (𝟙 ePt.{u}) m ▷ eInt.{u}) ≫ fatJoinTensorComparison ePt.{u} K₂ eInt.{u} ≫
      fatJoin.map (snd ePt.{u} eInt.{u}) (fst K₂ eInt.{u}) =
    fatJoinTensorComparison ePt.{u} K₁ eInt.{u} ≫
      fatJoin.map (snd ePt.{u} eInt.{u}) (fst K₁ eInt.{u}) ≫
      fatJoin.map (𝟙 eInt.{u}) m := by
  apply ((tensorRight eInt.{u}).map_isPushout
    (IsPushout.of_hasPushout (fatJoinUpperEnd ePt.{u} K₁) (snd ePt.{u} K₁))).hom_ext
  · apply ((tensorRight eInt.{u}).map_isPushout
      (IsPushout.of_hasPushout (SSet.ι₀ : ePt.{u} ⊗ K₁ ⟶ _) (fst ePt.{u} K₁))).hom_ext
    · rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      change (fatJoinCylinder ePt.{u} K₁ ▷ eInt.{u}) ≫ _ =
        (fatJoinCylinder ePt.{u} K₁ ▷ eInt.{u}) ≫ _
      rw [← comp_whiskerRight_assoc, fatJoin.cylinder_map, comp_whiskerRight_assoc,
        reassoc_of% fatJoinTensorComparison_cylinder,
        reassoc_of% fatJoinTensorComparison_cylinder,
        fatJoin.cylinder_map, fatJoin.cylinder_map_assoc, fatJoin.cylinder_map]
      simp only [← Category.assoc]
      congr 1
    · rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      change (fatJoinInl ePt.{u} K₁ ▷ eInt.{u}) ≫ _ =
        (fatJoinInl ePt.{u} K₁ ▷ eInt.{u}) ≫ _
      rw [← comp_whiskerRight_assoc, fatJoin.inl_map, comp_whiskerRight_assoc,
        fatJoinTensorComparison_inl_assoc, fatJoinTensorComparison_inl_assoc,
        fatJoin.inl_map, fatJoin.inl_map_assoc, fatJoin.inl_map,
        id_whiskerRight, Category.id_comp, Category.id_comp]
  · change (fatJoinInr ePt.{u} K₁ ▷ eInt.{u}) ≫ _ =
      (fatJoinInr ePt.{u} K₁ ▷ eInt.{u}) ≫ _
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc,
      fatJoinTensorComparison_inr_assoc, fatJoinTensorComparison_inr_assoc,
      fatJoin.inr_map, fatJoin.inr_map_assoc, fatJoin.inr_map,
      whiskerRight_fst_assoc]

private theorem fatJoinTensorComparison_end {C K : SSet.{u}} {d : K ⟶ C}
    (f : eInt.{u} ⟶ fatOvercategory d) (v : eInt.{u} _⦋0⦌) :
    transportEnd (fatJoin ePt.{u} K) v ≫
      fatJoinTensorComparison ePt.{u} K eInt.{u} ≫
      fatJoin.map (snd ePt.{u} eInt.{u}) (fst K eInt.{u}) ≫
      (fatOvercategoryHomEquiv d eInt.{u} f).val =
    (fatOvercategoryHomEquiv d ePt.{u} (SSet.const v ≫ f)).val := by
  change lift (𝟙 _) (SSet.const v) ≫ _ = _
  rw [fatJoinTensorComparison_atPoint_assoc, ← fatJoin.map_comp_assoc,
    lift_snd, lift_fst, fatOvercategoryHomEquiv_naturality]

private theorem fatTarget_isHFinal_iff_of_homotopy {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (γ : eInt.{u} ⟶ fatHemisphereTarget e i)
    (p₀ p₁ : ePt.{u} ⟶ fatHemisphereTarget e i)
    (hγ₀ : SSet.const SSet.coherentIso.x₀ ≫ γ = p₀)
    (hγ₁ : SSet.const SSet.coherentIso.x₁ ≫ γ = p₁) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv p₀) ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv p₁) := by
  let A_γ : fatJoin ePt.{u} (Equator.{u} i ⊗ eEdge.{u}) ⊗ eInt.{u} ⟶ C :=
    fatJoinTensorComparison ePt.{u} (Equator.{u} i ⊗ eEdge.{u}) eInt.{u} ≫
      fatJoin.map (snd ePt.{u} eInt.{u}) (fst (Equator.{u} i ⊗ eEdge.{u}) eInt.{u}) ≫
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator.{u} i)) eInt.{u}
        (γ ≫ fatTargetEquator e i)).val
  let B_γ : fatJoin ePt.{u} (Upper.{u} i) ⊗ eInt.{u} ⟶ C :=
    fatJoinTensorComparison ePt.{u} (Upper.{u} i) eInt.{u} ≫
      fatJoin.map (snd ePt.{u} eInt.{u}) (fst (Upper.{u} i) eInt.{u}) ≫
      (fatOvercategoryHomEquiv (SSet.const y : Upper.{u} i ⟶ C) eInt.{u}
        (γ ≫ fatTargetUpper e i)).val
  refine fatTarget_isHFinal_iff_of_transport e i e p₀ p₁ A_γ B_γ ?_ ?_ ?_ ?_ ?_
  · dsimp only [A_γ, B_γ]
    change (fatJoin.map (𝟙 ePt.{u}) (equatorUpper i) ▷ eInt.{u}) ≫ _ =
      (fatJoin.map (𝟙 ePt.{u}) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) ▷ eInt.{u}) ≫ _
    rw [reassoc_of% fatJoinTensorComparison_switch (equatorUpper i),
      reassoc_of% fatJoinTensorComparison_switch (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u})]
    congr 2
    rw [← fatRestrict_probe (equatorUpper i) (SSet.comp_const _ y),
      ← fatRestrict_probe (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) (cylinderDiagram_top e _),
      Category.assoc, Category.assoc]
    exact congrArg (fun t ↦ (fatOvercategoryHomEquiv _ _ (γ ≫ t)).val)
      (pullback.condition (f := equatorUp (y := y) i) (g := fatCylinderTop e (Equator.{u} i)))
  · exact (fatJoinTensorComparison_end (γ ≫ fatTargetEquator e i) SSet.coherentIso.x₀).trans (by rw [← Category.assoc, hγ₀])
  · exact (fatJoinTensorComparison_end (γ ≫ fatTargetUpper e i) SSet.coherentIso.x₀).trans (by rw [← Category.assoc, hγ₀])
  · exact (fatJoinTensorComparison_end (γ ≫ fatTargetEquator e i) SSet.coherentIso.x₁).trans (by rw [← Category.assoc, hγ₁])
  · exact (fatJoinTensorComparison_end (γ ≫ fatTargetUpper e i) SSet.coherentIso.x₁).trans (by rw [← Category.assoc, hγ₁])

set_option maxHeartbeats 2800000 in
/-- Transport an initial-chart target restriction edge `L₀ : Δ[1] ⟶ fatHemisphereTarget e₀ i`
across a retained moving base cylinder `(W, V)` and starting target cylinder `(A_res, B_res)`
into an edge `L₁` in `fatHemisphereTargetInSlice e i` over an edge `k₁' : Edge a b'`
in `boundarySlice e`, retaining both the base edge cylinder `V_edge`, the relative
deformation `H_base` from `v₁_edge` to `k₁' ≫ fatBoundaryBaseMap e` fixing `a`,
and finality preservation from `stdSimplex.δ 0 ≫ L₀` to `w_b'.left ≫ fatTargetUnbased e i`. -/
theorem exists_fatTargetEdgeTransport {C : SSet.{u}} [C.Quasicategory]
    {x₀ y₀ x y : C _⦋0⦌} (e₀ : Edge x₀ y₀) (e : Edge x y) (i : ℕ)
    (a : (boundarySlice e) _⦋0⦌)
    (s_res : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (L₀ : eEdge.{u} ⟶ fatHemisphereTarget e₀ i)
    (W : eEdge.{u} ⊗ eInt.{u} ⟶ C)
    (_hW₀ : transportEnd eEdge.{u} SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (hW₁ : transportEnd eEdge.{u} SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e.edge)
    (V : fatJoin ePt.{u} eEdge.{u} ⊗ eInt.{u} ⟶ C)
    (hVbase : (fatJoinInr ePt.{u} eEdge.{u} ▷ eInt.{u}) ≫ V = W)
    (hV₀ : transportEnd (fatJoin ePt.{u} eEdge.{u}) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) ePt.{u}
        ((stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatHemisphereTargetEvaluation e₀ i)).val)
    (hV₁ : transportEnd (fatJoin ePt.{u} eEdge.{u}) SSet.coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) ePt.{u}
        (pointClass a ≫ fatBoundaryBaseMap e)).val)
    (A_res : fatJoin ePt.{u} (Equator.{u} i ⊗ eEdge.{u}) ⊗ eInt.{u} ⟶ C)
    (B_res : fatJoin ePt.{u} (Upper.{u} i) ⊗ eInt.{u} ⟶ C)
    (hA₀ : transportEnd _ SSet.coherentIso.x₀ ≫ A_res =
      (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator.{u} i)) ePt.{u}
        ((stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetEquator e₀ i)).val)
    (hB₀ : transportEnd _ SSet.coherentIso.x₀ ≫ B_res =
      (fatOvercategoryHomEquiv (SSet.const y₀ : Upper.{u} i ⟶ C) ePt.{u}
        ((stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetUpper e₀ i)).val)
    (hA₁ : transportEnd _ SSet.coherentIso.x₁ ≫ A_res =
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator.{u} i)) ePt.{u}
        (s_res.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val)
    (hB₁ : transportEnd _ SSet.coherentIso.x₁ ≫ B_res =
      (fatOvercategoryHomEquiv (SSet.const y : Upper.{u} i ⟶ C) ePt.{u}
        (s_res.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val)
    (hAj : (fatJoin.map (𝟙 ePt.{u}) (equatorLastEdge i) ▷ eInt.{u}) ≫ A_res = V)
    (hBj : (fatJoin.map (𝟙 ePt.{u}) (equatorUpper i) ▷ eInt.{u}) ≫ B_res =
      (fatJoin.map (𝟙 ePt.{u}) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) ▷ eInt.{u}) ≫ A_res)
    (hAb : (fatJoinInr ePt.{u} (Equator.{u} i ⊗ eEdge.{u}) ▷ eInt.{u}) ≫ A_res =
      (snd (Equator.{u} i) eEdge.{u} ▷ eInt.{u}) ≫ W)
    (hBb : (fatJoinInr ePt.{u} (Upper.{u} i) ▷ eInt.{u}) ≫ B_res =
      ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ eInt.{u}) ≫ W) :
    ∃ (V_edge : fatJoin eEdge.{u} eEdge.{u} ⊗ eInt.{u} ⟶ C)
      (v₁_edge : eEdge.{u} ⟶ fatBoundaryBase e)
      (b' : (boundarySlice e) _⦋0⦌)
      (k₁' : Edge a b')
      (H_base : eEdge.{u} ⊗ eInt.{u} ⟶ fatBoundaryBase e)
      (w_b' : Over.mk (pointClass b') ⟶ fatHemisphereTargetInSlice e i)
      (L₁ : eEdge.{u} ⟶ (fatHemisphereTargetInSlice e i).left),
      transportEnd (fatJoin eEdge.{u} eEdge.{u}) SSet.coherentIso.x₀ ≫ V_edge =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) eEdge.{u}
          (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val ∧
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u}) ▷ eInt.{u}) ≫ V_edge = V ∧
      (fatJoinInr eEdge.{u} eEdge.{u} ▷ eInt.{u}) ≫ V_edge = W ∧
      transportEnd (fatJoin eEdge.{u} eEdge.{u}) SSet.coherentIso.x₁ ≫ V_edge =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) eEdge.{u} v₁_edge).val ∧
      transportEnd eEdge.{u} SSet.coherentIso.x₀ ≫ H_base = v₁_edge ∧
      transportEnd eEdge.{u} SSet.coherentIso.x₁ ≫ H_base =
        SSet.yonedaEquiv.symm k₁'.edge ≫ fatBoundaryBaseMap e ∧
      (stdSimplex.δ (1 : Fin 2) ▷ eInt.{u}) ≫ H_base =
        fst ePt.{u} eInt.{u} ≫ pointClass a ≫ fatBoundaryBaseMap e ∧
      L₁ ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm k₁'.edge ∧
      stdSimplex.δ (1 : Fin 2) ≫ L₁ = s_res.left ∧
      stdSimplex.δ (0 : Fin 2) ≫ L₁ = w_b'.left ∧
      (SimplicialMap.IsHFinal (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ L₀)) ↔
        SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased e i))) := by
  let V₀_edge := (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) eEdge.{u}
    (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val
  have hV₀' : transportEnd (fatJoin ePt.{u} eEdge.{u}) SSet.coherentIso.x₀ ≫ V =
      fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u}) ≫ V₀_edge := by
    rw [hV₀, Category.assoc]
    exact fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (1 : Fin 2)) _
  obtain ⟨V_edge, hVe₀, hVe_start, hVe_base⟩ :=
    exists_fatBaseEdgeTransport W V V₀_edge hVbase hV₀'
  let A₀_cone := (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator.{u} i)) eEdge.{u}
    (L₀ ≫ fatTargetEquator e₀ i)).val
  let B₀_cone := (fatOvercategoryHomEquiv (SSet.const y₀ : Upper.{u} i ⟶ C) eEdge.{u}
    (L₀ ≫ fatTargetUpper e₀ i)).val
  have hA₀_sub : transportEnd _ SSet.coherentIso.x₀ ≫ V_edge =
      fatJoin.map (𝟙 eEdge.{u}) (equatorLastEdge i) ≫ A₀_cone := by
    rw [hVe₀]
    dsimp only [V₀_edge, A₀_cone]
    rw [fatHemisphereTargetEvaluation, ← Category.assoc, fatCylinderEvaluation,
      fatCylinderRestrict, fatRestrict_comp, fatRestrict_probe]
  have hA₀_start : transportEnd _ SSet.coherentIso.x₀ ≫ A_res =
      fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫ A₀_cone := by
    rw [hA₀, Category.assoc]
    exact fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (1 : Fin 2)) _
  have hA_compat : (fatJoin.map (𝟙 ePt.{u}) (equatorLastEdge i) ▷ eInt.{u}) ≫ A_res =
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 eEdge.{u}) ▷ eInt.{u}) ≫ V_edge :=
    hAj.trans hVe_start.symm
  have : Mono (equatorLastEdge.{u} i) := by
    have : ∀ d, Mono ((equatorLastEdge.{u} i).app d) := fun d => by
      rw [CategoryTheory.mono_iff_injective]
      intro a b hab
      exact congrArg Prod.snd hab
    exact NatTrans.mono_of_mono_app _
  obtain ⟨Φ_A, hΦA₀, hΦA_sub, hΦA_start⟩ :=
    exists_fatConeEdgeTransport (equatorLastEdge i) A₀_cone V_edge A_res hA₀_sub hA₀_start hA_compat
  let subB := (fatJoin.map (𝟙 eEdge.{u})
    (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) ▷ eInt.{u}) ≫ Φ_A
  have hB₀_sub : transportEnd _ SSet.coherentIso.x₀ ≫ subB =
      fatJoin.map (𝟙 eEdge.{u}) (equatorUpper i) ≫ B₀_cone := by
    dsimp only [subB, B₀_cone, A₀_cone]
    rw [transportEnd_natural_assoc, hΦA₀,
      ← fatRestrict_probe (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) (cylinderDiagram_top e₀ _),
      ← fatRestrict_probe (equatorUpper i) (SSet.comp_const _ y₀)]
    congr 2
    rw [Category.assoc, Category.assoc]
    exact (congrArg (L₀ ≫ ·) (pullback.condition (f := equatorUp (y := y₀) i)
      (g := fatCylinderTop e₀ (Equator.{u} i)))).symm
  have hB₀_start : transportEnd _ SSet.coherentIso.x₀ ≫ B_res =
      fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫ B₀_cone := by
    rw [hB₀, Category.assoc]
    exact fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (1 : Fin 2)) _
  have hB_compat : (fatJoin.map (𝟙 ePt.{u}) (equatorUpper i) ▷ eInt.{u}) ≫ B_res =
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 (Equator.{u} i)) ▷ eInt.{u}) ≫ subB := by
    dsimp only [subB]
    rw [hBj, ← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.comp_id, Category.id_comp,
      show fatJoin.map (stdSimplex.δ (1 : Fin 2)) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) =
        fatJoin.map (𝟙 ePt.{u}) (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ eEdge.{u}) ≫
          fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 _) by
        rw [← fatJoin.map_comp, Category.id_comp, Category.comp_id],
      comp_whiskerRight_assoc, hΦA_start]
  obtain ⟨Φ_B, hΦB₀, hΦB_sub, hΦB_start⟩ :=
    exists_fatConeEdgeTransport (equatorUpper i) B₀_cone subB B_res hB₀_sub hB₀_start hB_compat
  have hΦA_base : (fatJoinInr eEdge.{u} (Equator.{u} i ⊗ eEdge.{u}) ▷ eInt.{u}) ≫ Φ_A =
      (snd (Equator.{u} i) eEdge.{u} ▷ eInt.{u}) ≫ W := by
    have hinr : fatJoinInr eEdge.{u} (Equator.{u} i ⊗ eEdge.{u}) =
        fatJoinInr ePt.{u} (Equator.{u} i ⊗ eEdge.{u}) ≫
          fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 _) := by
      rw [fatJoin.inr_map, Category.id_comp]
    rw [hinr, comp_whiskerRight_assoc, hΦA_start, hAb]
  have hΦB_base : (fatJoinInr eEdge.{u} (Upper.{u} i) ▷ eInt.{u}) ≫ Φ_B =
      ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ eInt.{u}) ≫ W := by
    have hinr : fatJoinInr eEdge.{u} (Upper.{u} i) =
        fatJoinInr ePt.{u} (Upper.{u} i) ≫ fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 _) := by
      rw [fatJoin.inr_map, Category.id_comp]
    rw [hinr, comp_whiskerRight_assoc, hΦB_start, hBb]
  have hv₁_base : fatJoinInr eEdge.{u} eEdge.{u} ≫ transportEnd _ SSet.coherentIso.x₁ ≫ V_edge =
      SSet.yonedaEquiv.symm e.edge := by
    rw [← transportEnd_natural_assoc, hVe_base, hW₁]
  let v₁_edge : eEdge.{u} ⟶ fatBoundaryBase e :=
    (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) eEdge.{u}).symm
      ⟨transportEnd _ SSet.coherentIso.x₁ ≫ V_edge, hv₁_base⟩
  have hv₁_val : transportEnd (fatJoin eEdge.{u} eEdge.{u}) SSet.coherentIso.x₁ ≫ V_edge =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) eEdge.{u} v₁_edge).val := by
    dsimp only [v₁_edge]
    rw [Equiv.apply_symm_apply]
  have hv₁_start : stdSimplex.δ (1 : Fin 2) ≫ v₁_edge = pointClass a ≫ fatBoundaryBaseMap e := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) ePt.{u}).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, ← hv₁_val, ← transportEnd_natural_assoc, hVe_start, hV₁]
  have hΦA₁_base : fatJoinInr eEdge.{u} _ ≫ transportEnd _ SSet.coherentIso.x₁ ≫ Φ_A =
      cylinderDiagram e (Equator.{u} i) := by
    rw [← transportEnd_natural_assoc, hΦA_base, transportEnd_natural_assoc, hW₁]; rfl
  have hΦB₁_base : fatJoinInr eEdge.{u} _ ≫ transportEnd _ SSet.coherentIso.x₁ ≫ Φ_B =
      SSet.const y := by
    rw [← transportEnd_natural_assoc, hΦB_base, transportEnd_natural_assoc, hW₁,
      Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let eq₁_raw : eEdge.{u} ⟶ fatOvercategory (cylinderDiagram e (Equator.{u} i)) :=
    (fatOvercategoryHomEquiv _ _).symm ⟨transportEnd _ SSet.coherentIso.x₁ ≫ Φ_A, hΦA₁_base⟩
  let up₁_raw : eEdge.{u} ⟶ fatOvercategory (SSet.const y : Upper.{u} i ⟶ C) :=
    (fatOvercategoryHomEquiv _ _).symm ⟨transportEnd _ SSet.coherentIso.x₁ ≫ Φ_B, hΦB₁_base⟩
  have heq₁_raw : (fatOvercategoryHomEquiv _ _ eq₁_raw).val =
      transportEnd _ SSet.coherentIso.x₁ ≫ Φ_A :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hup₁_raw : (fatOvercategoryHomEquiv _ _ up₁_raw).val =
      transportEnd _ SSet.coherentIso.x₁ ≫ Φ_B :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcompat_raw : up₁_raw ≫ equatorUp i = eq₁_raw ≫ fatCylinderTop e (Equator.{u} i) := by
    apply (fatOvercategoryHomEquiv (SSet.const y : Equator.{u} i ⟶ C) eEdge.{u}).injective
    apply Subtype.ext
    rw [equatorUp, fatCylinderTop, fatRestrict_probe, fatRestrict_probe, hup₁_raw, heq₁_raw,
      ← transportEnd_natural_assoc, ← transportEnd_natural_assoc, hΦB_sub]
  let L₁_raw : eEdge.{u} ⟶ fatHemisphereTarget e i := pullback.lift up₁_raw eq₁_raw hcompat_raw
  have hL₁_raw_eval : L₁_raw ≫ fatHemisphereTargetEvaluation e i = v₁_edge := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) eEdge.{u}).injective
    apply Subtype.ext
    dsimp only [L₁_raw]
    rw [fatHemisphereTargetEvaluation, ← Category.assoc, pullback.lift_snd,
      fatCylinderEvaluation, fatCylinderRestrict, fatRestrict_comp, fatRestrict_probe,
      heq₁_raw, ← transportEnd_natural_assoc, hΦA_sub, hv₁_val]
  have hL₁_raw_start : stdSimplex.δ (1 : Fin 2) ≫ L₁_raw = s_res.left ≫ fatTargetUnbased e i := by
    apply pullback.hom_ext
    · apply (fatOvercategoryHomEquiv (SSet.const y : Upper.{u} i ⟶ C) ePt.{u}).injective
      apply Subtype.ext
      dsimp only [L₁_raw]
      rw [Category.assoc, pullback.lift_fst, fatOvercategoryHomEquiv_naturality, hup₁_raw,
        ← transportEnd_natural_assoc, hΦB_start, hB₁]
      rfl
    · apply (fatOvercategoryHomEquiv (cylinderDiagram e (Equator.{u} i)) ePt.{u}).injective
      apply Subtype.ext
      dsimp only [L₁_raw]
      rw [Category.assoc, pullback.lift_snd, fatOvercategoryHomEquiv_naturality, heq₁_raw,
        ← transportEnd_natural_assoc, hΦA_start, hA₁]
      rfl
  -- Step 2: Retract `v₁_edge` into `boundarySlice e` via `exists_relativeDeformationRetraction`
  let : Mono (fatBoundaryBaseMap e) := fatBoundaryBaseMap_mono e
  obtain ⟨ρ, H_ret, hρ, hH_ret₀, hH_ret₁, hH_ret_fix⟩ :=
    exists_relativeDeformationRetraction (fatBoundaryBaseMap e) (fatBoundaryBaseMap_categorical e)
  let k₁_map : eEdge.{u} ⟶ boundarySlice e := v₁_edge ≫ ρ
  have hk₁_src : stdSimplex.δ (1 : Fin 2) ≫ k₁_map = pointClass a := by
    dsimp only [k₁_map]
    rw [← Category.assoc, hv₁_start, Category.assoc, hρ, Category.comp_id]
  let b' : (boundarySlice e) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ k₁_map)
  let k₁' : Edge a b' :=
    edgeOfMap k₁_map hk₁_src (by
      change stdSimplex.δ (0 : Fin 2) ≫ k₁_map = SSet.const (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
  have hk₁'_map : SSet.yonedaEquiv.symm k₁'.edge = k₁_map := Equiv.symm_apply_apply _ _
  let H_base : eEdge.{u} ⊗ eInt.{u} ⟶ fatBoundaryBase e := (v₁_edge ▷ eInt.{u}) ≫ H_ret
  have hHb₀ : transportEnd eEdge.{u} SSet.coherentIso.x₀ ≫ H_base = v₁_edge := by
    dsimp only [H_base]
    rw [transportEnd_natural_assoc, hH_ret₀, Category.comp_id]
  have hHb₁ : transportEnd eEdge.{u} SSet.coherentIso.x₁ ≫ H_base =
      SSet.yonedaEquiv.symm k₁'.edge ≫ fatBoundaryBaseMap e := by
    dsimp only [H_base]
    rw [transportEnd_natural_assoc, hH_ret₁, hk₁'_map, Category.assoc]
  have hHb_start : (stdSimplex.δ (1 : Fin 2) ▷ eInt.{u}) ≫ H_base =
      fst ePt.{u} eInt.{u} ≫ pointClass a ≫ fatBoundaryBaseMap e := by
    dsimp only [H_base]
    rw [← comp_whiskerRight_assoc, hv₁_start, comp_whiskerRight_assoc, hH_ret_fix,
      whiskerRight_fst_assoc]
  -- Step 3: Lift `H_base` along the categorical fibration `fatHemisphereTargetEvaluation e i`
  let t : ePt.{u} ⟶ eInt.{u} := SSet.const SSet.coherentIso.x₀
  let : Mono t := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have ht : categoricalEquivalences t := by
    change categoricalEquivalences (SSet.const SSet.coherentIso.x₀ : ePt.{u} ⟶ eInt.{u})
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact SSet.coherentIso.categoricalEquivalence_sourceInclusion
  let P_tgt := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (stdSimplex.δ (1 : Fin 2) : ePt.{u} ⟶ eEdge.{u}) t
  have htop_tgt : (stdSimplex.δ (1 : Fin 2) ▷ ePt.{u}) ≫ fst eEdge.{u} ePt.{u} ≫ L₁_raw =
      (ePt.{u} ◁ t) ≫ fst ePt.{u} eInt.{u} ≫ s_res.left ≫ fatTargetUnbased e i := by
    rw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc, hL₁_raw_start]
  have hs_res_eval : (s_res.left ≫ fatTargetUnbased e i) ≫ fatHemisphereTargetEvaluation e i =
      pointClass a ≫ fatBoundaryBaseMap e := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap e) (Over.w s_res)
  have pt₁ : P_tgt.inl ≫ P_tgt.ι = eEdge.{u} ◁ t := P_tgt.inl_ι
  have pt₂ : P_tgt.inr ≫ P_tgt.ι = stdSimplex.δ (1 : Fin 2) ▷ eInt.{u} := P_tgt.inr_ι
  let sq_tgt : CommSq
      (P_tgt.isPushout.desc (fst eEdge.{u} ePt.{u} ≫ L₁_raw)
        (fst ePt.{u} eInt.{u} ≫ s_res.left ≫ fatTargetUnbased e i) htop_tgt)
      P_tgt.ι (fatHemisphereTargetEvaluation e i) H_base := ⟨by
    apply P_tgt.isPushout.hom_ext
    · rw [P_tgt.isPushout.inl_desc_assoc, ← Category.assoc, pt₁]
      have hend : eEdge.{u} ◁ t = fst eEdge.{u} ePt.{u} ≫ transportEnd eEdge.{u} SSet.coherentIso.x₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [t, SSet.comp_const]
      rw [hend, show (fst eEdge.{u} ePt.{u} ≫ transportEnd eEdge.{u} SSet.coherentIso.x₀) ≫ H_base =
          fst eEdge.{u} ePt.{u} ≫ transportEnd eEdge.{u} SSet.coherentIso.x₀ ≫ H_base from
          Category.assoc _ _ _,
        hHb₀, Category.assoc, hL₁_raw_eval]
    · rw [P_tgt.isPushout.inr_desc_assoc,
        show P_tgt.inr ≫ P_tgt.ι ≫ H_base = (P_tgt.inr ≫ P_tgt.ι) ≫ H_base from
          (Category.assoc _ _ _).symm,
        pt₂, hHb_start,
        show (fst ePt.{u} eInt.{u} ≫ s_res.left ≫ fatTargetUnbased e i) ≫
            fatHemisphereTargetEvaluation e i =
          fst ePt.{u} eInt.{u} ≫ (s_res.left ≫ fatTargetUnbased e i) ≫
            fatHemisphereTargetEvaluation e i by simp only [Category.assoc],
        hs_res_eval]⟩
  let : sq_tgt.HasLift :=
    (categoricalFibration_of_rightFibrations (fatHemisphereTargetEvaluation_rightFibrations e i)
      P_tgt.ι (categoricalAnodyneExtensions_pushoutObjObjι P_tgt (Or.inr ht))).sq_hasLift sq_tgt
  let Ψ_tgt : eEdge.{u} ⊗ eInt.{u} ⟶ fatHemisphereTarget e i := sq_tgt.lift
  have hΨ_x₀ : transportEnd eEdge.{u} SSet.coherentIso.x₀ ≫ Ψ_tgt = L₁_raw := by
    let s := lift (𝟙 eEdge.{u}) (SSet.stdSimplex.isTerminalObj₀.from eEdge.{u})
    have he : s ≫ (eEdge.{u} ◁ t) = transportEnd eEdge.{u} SSet.coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, t, SSet.comp_const]
    rw [← he, Category.assoc, ← pt₁, Category.assoc, sq_tgt.fac_left,
      P_tgt.isPushout.inl_desc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hΨ_start : (stdSimplex.δ (1 : Fin 2) ▷ eInt.{u}) ≫ Ψ_tgt =
      fst ePt.{u} eInt.{u} ≫ s_res.left ≫ fatTargetUnbased e i := by
    rw [← pt₂, Category.assoc, sq_tgt.fac_left, P_tgt.isPushout.inr_desc]
  have hΨ_proj : Ψ_tgt ≫ fatHemisphereTargetEvaluation e i = H_base := sq_tgt.fac_right
  -- Extract `L₁` at `x₁`
  let L₁_unbased : eEdge.{u} ⟶ fatHemisphereTarget e i :=
    transportEnd eEdge.{u} SSet.coherentIso.x₁ ≫ Ψ_tgt
  have hL₁_unb_eval : L₁_unbased ≫ fatHemisphereTargetEvaluation e i =
      SSet.yonedaEquiv.symm k₁'.edge ≫ fatBoundaryBaseMap e := by
    dsimp only [L₁_unbased]
    rw [Category.assoc, hΨ_proj, hHb₁]
  let L₁ : eEdge.{u} ⟶ (fatHemisphereTargetInSlice e i).left :=
    pullback.lift L₁_unbased (SSet.yonedaEquiv.symm k₁'.edge) hL₁_unb_eval
  have hL₁_hom : L₁ ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm k₁'.edge :=
    pullback.lift_snd _ _ _
  have hL₁_unb : L₁ ≫ fatTargetUnbased e i = L₁_unbased := pullback.lift_fst _ _ _
  have hL₁_start : stdSimplex.δ (1 : Fin 2) ≫ L₁ = s_res.left := by
    apply pullback.hom_ext
    · change (stdSimplex.δ (1 : Fin 2) ≫ L₁) ≫ fatTargetUnbased e i =
        s_res.left ≫ fatTargetUnbased e i
      rw [Category.assoc, hL₁_unb]
      dsimp only [L₁_unbased]
      rw [← transportEnd_natural_assoc, hΨ_start]
      change lift (𝟙 ePt.{u}) (SSet.const SSet.coherentIso.x₁) ≫ fst ePt.{u} eInt.{u} ≫ _ = _
      rw [lift_fst_assoc, Category.id_comp]
    · change (stdSimplex.δ (1 : Fin 2) ≫ L₁) ≫ (fatHemisphereTargetInSlice e i).hom =
        s_res.left ≫ (fatHemisphereTargetInSlice e i).hom
      rw [Category.assoc, hL₁_hom, hk₁'_map, hk₁_src]
      exact (Over.w s_res).symm
  let w_b' : Over.mk (pointClass b') ⟶ fatHemisphereTargetInSlice e i :=
    Over.homMk (stdSimplex.δ (0 : Fin 2) ≫ L₁) (by
      rw [Category.assoc, hL₁_hom, k₁'.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]; rfl)
  have hL₁_end : stdSimplex.δ (0 : Fin 2) ≫ L₁ = w_b'.left := rfl
  -- Step 4: Transfer finality across `(Φ_A, Φ_B)` at `δ 0` and then across `Ψ_tgt` at `δ 0`
  have hfin₁ : SimplicialMap.IsHFinal (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ L₀)) ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ L₁_raw)) := by
    let A_end := (fatJoin.map (stdSimplex.δ (0 : Fin 2)) (𝟙 (Equator.{u} i ⊗ eEdge.{u})) ▷ eInt.{u}) ≫ Φ_A
    let B_end := (fatJoin.map (stdSimplex.δ (0 : Fin 2)) (𝟙 (Upper.{u} i)) ▷ eInt.{u}) ≫ Φ_B
    refine fatTarget_isHFinal_iff_of_transport e i e₀
      (stdSimplex.δ (0 : Fin 2) ≫ L₀) (stdSimplex.δ (0 : Fin 2) ≫ L₁_raw)
      A_end B_end ?_ ?_ ?_ ?_ ?_
    · dsimp only [A_end, B_end]
      rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.id_comp, Category.comp_id,
        show fatJoin.map (stdSimplex.δ (0 : Fin 2)) (equatorUpper i) =
          fatJoin.map (stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫ fatJoin.map (𝟙 eEdge.{u}) (equatorUpper i) by
          rw [← fatJoin.map_comp, Category.comp_id, Category.id_comp],
        comp_whiskerRight_assoc, hΦB_sub]
      dsimp only [subB]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← fatJoin.map_comp,
        ← fatJoin.map_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    · dsimp only [A_end]
      rw [transportEnd_natural_assoc, hΦA₀, Category.assoc]
      exact (fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (0 : Fin 2)) _).symm
    · dsimp only [B_end]
      rw [transportEnd_natural_assoc, hΦB₀, Category.assoc]
      exact (fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (0 : Fin 2)) _).symm
    · dsimp only [A_end]
      rw [transportEnd_natural_assoc, ← heq₁_raw, Category.assoc]
      have hfst : eq₁_raw = L₁_raw ≫ fatTargetEquator e i := (pullback.lift_snd _ _ _).symm
      rw [hfst]
      exact (fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (0 : Fin 2)) _).symm
    · dsimp only [B_end]
      rw [transportEnd_natural_assoc, ← hup₁_raw, Category.assoc]
      have hsnd : up₁_raw = L₁_raw ≫ fatTargetUpper e i := (pullback.lift_fst _ _ _).symm
      rw [hsnd]
      exact (fatOvercategoryHomEquiv_naturality _ (stdSimplex.δ (0 : Fin 2)) _).symm
  have hfin₂ : SimplicialMap.IsHFinal (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ L₁_raw)) ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased e i)) := by
    let γ : eInt.{u} ⟶ fatHemisphereTarget e i :=
      lift (SSet.stdSimplex.isTerminalObj₀.from eInt.{u} ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 eInt.{u}) ≫ Ψ_tgt
    have hγ₀ : SSet.const SSet.coherentIso.x₀ ≫ γ = stdSimplex.δ (0 : Fin 2) ≫ L₁_raw := by
      dsimp only [γ]
      rw [← Category.assoc,
        show SSet.const SSet.coherentIso.x₀ ≫
            lift (SSet.stdSimplex.isTerminalObj₀.from eInt.{u} ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 eInt.{u}) =
          stdSimplex.δ (0 : Fin 2) ≫ transportEnd eEdge.{u} SSet.coherentIso.x₀ by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lift_fst, Category.assoc]
            rw [← Category.assoc, show SSet.const SSet.coherentIso.x₀ ≫
              SSet.stdSimplex.isTerminalObj₀.from eInt.{u} = 𝟙 _ from
              SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, Category.comp_id]
          · simp [SSet.comp_const],
        Category.assoc, hΨ_x₀]
    have hγ₁ : SSet.const SSet.coherentIso.x₁ ≫ γ = w_b'.left ≫ fatTargetUnbased e i := by
      dsimp only [γ]
      rw [← Category.assoc,
        show SSet.const SSet.coherentIso.x₁ ≫
            lift (SSet.stdSimplex.isTerminalObj₀.from eInt.{u} ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 eInt.{u}) =
          stdSimplex.δ (0 : Fin 2) ≫ transportEnd eEdge.{u} SSet.coherentIso.x₁ by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lift_fst, Category.assoc]
            rw [← Category.assoc, show SSet.const SSet.coherentIso.x₁ ≫
              SSet.stdSimplex.isTerminalObj₀.from eInt.{u} = 𝟙 _ from
              SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, Category.comp_id]
          · simp [SSet.comp_const],
        Category.assoc]
      change stdSimplex.δ (0 : Fin 2) ≫ L₁_unbased = _
      rw [← hL₁_unb, ← Category.assoc, hL₁_end]
    exact fatTarget_isHFinal_iff_of_homotopy e i γ
      (stdSimplex.δ (0 : Fin 2) ≫ L₁_raw) (w_b'.left ≫ fatTargetUnbased e i) hγ₀ hγ₁
  exact ⟨V_edge, v₁_edge, b', k₁', H_base, w_b', L₁,
    hVe₀, hVe_start, hVe_base, hv₁_val, hHb₀, hHb₁, hHb_start,
    hL₁_hom, hL₁_start, hL₁_end, hfin₁.trans hfin₂⟩

end FatEdgeTransport

end

end HigherToposTheory.RelativeHomotopyBoundary

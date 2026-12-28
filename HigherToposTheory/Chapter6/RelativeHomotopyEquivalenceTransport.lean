module

public import HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import all HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
import all HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.SpacesRelativeZeroTruncation
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Equivalence-square transport and general exactness in `spaces.{u}` (HTT Remark 6.5.1.5)

This module proves:
1. `RelativeHomotopySeq.exactness_iff_of_equivalenceSquare`: for any equivalence square
   `H : Δ[1] ⊗ Δ[1] ⟶ C` (`IsEquivalenceCylinder H`) between morphisms `f : Edge x y` and
   `f' : Edge x' y'` in a quasicategory `C`, exactness of `RelativeHomotopySeq f` is
   equivalent to exactness of `RelativeHomotopySeq f'`.
2. `isExact_of_edge_spaces`: for every morphism `f : Edge x y` in `spaces.{u}` and every
   `S : RelativeHomotopySeq f`, `S` is exact at all three positions in every degree `n : ℕ`.
-/

open CategoryTheory Limits Opposite SSet SSet.HomotopyCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem iso_inv_square {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞}
    (f : A ≅ B) (g : C ≅ D) (i : A ≅ C) (j : B ≅ D)
    (h : f.hom ≫ j.hom = i.hom ≫ g.hom) :
    f.inv ≫ i.hom = j.hom ≫ g.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem yonedaEquiv_symm_edge_id {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

/-! ### Section 1: Coherent-isomorphism helpers -/

section CoherentHelpers

private theorem stdSimplex_ext_eq' {m n : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    (h : ∀ i : Fin (m + 1),
      stdSimplex.asOrderHom (SSet.yonedaEquiv f) i =
        stdSimplex.asOrderHom (SSet.yonedaEquiv g) i) : f = g := by
  apply SSet.yonedaEquiv.injective
  exact SSet.stdSimplex.ext _ _ h

private def collapseEdgeSimplex : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin 4 ↦ if i.val = 3 then 1 else 0, by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.le_iff_val_le_val]⟩

/-- The edge-cone collapse `Δ[1] ★ Δ[1] ⟶ Δ[1]` sending `0, 1, 2 ↦ 0` and `3 ↦ 1`. -/
private def collapseEdgeConeMap :
    simplicialJoin (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  (simplicialJoinStdIso 1 1).hom ≫ stdSimplex.map collapseEdgeSimplex

private theorem inr_collapseEdgeConeMap :
    simplicialJoinInr (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ collapseEdgeConeMap =
      𝟙 (Δ[1] : SSet.{u}) := by
  dsimp only [collapseEdgeConeMap]
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  exact stdSimplex_ext_eq' fun j ↦ by fin_cases j <;> rfl

private theorem δ_collapseEdgeConeMap (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ collapseEdgeConeMap =
      collapseConeMap := by
  dsimp only [collapseEdgeConeMap, collapseConeMap]
  rw [← Category.assoc]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ i) (𝟙 ⦋1⦌)
  have hid : (stdSimplex.{u}.map (𝟙 ⦋1⦌)) = 𝟙 (Δ[1] : SSet.{u}) :=
    CategoryTheory.Functor.map_id _ _
  rw [hid] at h
  have h' : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 1).hom =
      (simplicialJoinStdIso 0 1).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋1⦌)) := h
  rw [h', Category.assoc]
  congr 1
  exact stdSimplex_ext_eq' fun j ↦ by fin_cases i <;> fin_cases j <;> rfl

private theorem leg_zero_collapseEdgeConeMap :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      collapseEdgeConeMap =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  dsimp only [collapseEdgeConeMap]
  rw [← Category.assoc, ← stdSimplex.δ_one_eq_const]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2))
  have hid : (stdSimplex.{u}.map (𝟙 ⦋1⦌)) = 𝟙 (Δ[1] : SSet.{u}) :=
    CategoryTheory.Functor.map_id _ _
  rw [hid] at h
  have h' : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (simplicialJoinStdIso 1 1).hom =
      (simplicialJoinStdIso 1 0).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2))) := h
  rw [h', Category.assoc]
  have h2 : stdSimplex.{u}.map (AugmentedSimplexCategory.tensorHomOf (𝟙 (⦋1⦌ : SimplexCategory))
      (SimplexCategory.δ (1 : Fin 2))) ≫ stdSimplex.{u}.map collapseEdgeSimplex =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
    stdSimplex_ext_eq' fun j ↦ by fin_cases j <;> rfl
  rw [h2, SSet.comp_const]

/-- Swap automorphism of `SSet.coherentIso.{u}` exchanging `x₀` and `x₁`. -/
private theorem exists_coherentIsoSwap :
    ∃ s : SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u},
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ s =
        SSet.const SSet.coherentIso.x₁ ∧
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ s =
        SSet.const SSet.coherentIso.x₀ := by
  let c0 : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₀
  let c1 : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₁
  let j : (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := coprod.desc c0 c1
  have hjMono : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    rintro ⟨⟨m⟩⟩
    rw [mono_iff_injective]
    intro a b hab
    have hSurj : ∀ x : ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})).obj (op ⦋m⦌),
        (∃ a₀, (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋m⦌) a₀ = x) ∨
        (∃ a₁, (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋m⦌) a₁ = x) := by
      intro x
      have hCol := Limits.Types.jointly_surjective_of_isColimit
        (Limits.isColimitOfPreserves ((evaluation _ _).obj (op ⦋m⦌))
          (Limits.coprodIsCoprod (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))) x
      obtain ⟨⟨k⟩, y, hy⟩ := hCol
      cases k
      · exact Or.inl ⟨y, hy⟩
      · exact Or.inr ⟨y, hy⟩
    have hVert (v : SSet.coherentIso.{u} _⦋0⦌) (y : (Δ[0] : SSet.{u}) _⦋m⦌) :
        SSet.coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
          ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}).app (op ⦋m⦌) y) = v := by
      change (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u}).app (op ⦋0⦌)
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op y) = v
      exact const_app_zero v _
    rcases hSurj a with ⟨a₀, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases hSurj b with ⟨b₀, rfl⟩ | ⟨b₁, rfl⟩
    · congr 1; exact SSet.stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    · exfalso
      have h1 : c0.app (op ⦋m⦌) a₀ = c1.app (op ⦋m⦌) b₁ := by
        simpa only [j, ← comp_apply, ← NatTrans.comp_app, coprod.inl_desc, coprod.inr_desc] using hab
      have h2 := congrArg (SSet.coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) h1
      rw [hVert, hVert] at h2
      exact coherentIso_x₀_ne_x₁ h2
    · exfalso
      have h1 : c1.app (op ⦋m⦌) a₁ = c0.app (op ⦋m⦌) b₀ := by
        simpa only [j, ← comp_apply, ← NatTrans.comp_app, coprod.inl_desc, coprod.inr_desc] using hab
      have h2 := congrArg (SSet.coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) h1
      rw [hVert, hVert] at h2
      exact coherentIso_x₀_ne_x₁ h2.symm
    · congr 1; exact SSet.stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hSq : CommSq (coprod.desc c1 c0) j
      (terminal.from SSet.coherentIso.{u})
      (terminal.from SSet.coherentIso.{u}) :=
    ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty j (terminal.from SSet.coherentIso.{u}) :=
    SSet.coherentIso.rlp_terminal_from j hjMono
  let : hSq.HasLift := HasLiftingProperty.sq_hasLift hSq
  refine ⟨hSq.lift, ?_, ?_⟩
  · have h := congrArg (coprod.inl ≫ ·) hSq.fac_left
    simpa only [j, Category.assoc, coprod.inl_desc_assoc, coprod.inl_desc] using h
  · have h := congrArg (coprod.inr ≫ ·) hSq.fac_left
    simpa only [j, Category.assoc, coprod.inr_desc_assoc, coprod.inr_desc] using h

set_option maxHeartbeats 1200000 in
/-- Edge-cone map `Δ[1] ★ coherentIso ⟶ coherentIso` extending `𝟙 coherentIso` on `inr`,
constant `x₀` on `0 ★ {x₀}`, and constant `x₁` on `1 ★ {x₁}`. -/
private theorem exists_coneEdgeCoherent :
    ∃ γ : simplicialJoin (Δ[1] : SSet.{u}) SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u},
      simplicialJoinInr (Δ[1] : SSet.{u}) SSet.coherentIso.{u} ≫ γ = 𝟙 SSet.coherentIso.{u} ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
        (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})) ≫ γ =
        SSet.const SSet.coherentIso.x₀ ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
        (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})) ≫ γ =
        SSet.const SSet.coherentIso.x₁ := by
  let I := SSet.coherentIso.{u}
  let J := simplicialJoin (Δ[1] : SSet.{u}) I
  let ir : I ⟶ J := simplicialJoinInr (Δ[1] : SSet.{u}) I
  let j₀ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ J :=
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I))
  let j₁ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ J :=
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I))
  let : Mono ir := LeanFormalizations.Quasicategories.mono_inr _ _
  have hir_inj (n : SimplexCategoryᵒᵖ) : Function.Injective (ir.app n) :=
    (mono_iff_injective (ir.app n)).1 inferInstance
  -- Projection `π₁ : Δ[1] ★ I ⟶ Δ[2]` distinguishing `inl 0`, `inl 1`, and `inr`.
  let π₁ : J ⟶ (Δ[2] : SSet.{u}) :=
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from I) ≫
      (simplicialJoinStdIso 1 0).hom
  have hπ₁_ir : ir ≫ π₁ = stdSimplex.isTerminalObj₀.from I ≫
      (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
    dsimp only [ir, π₁]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    congr 1; exact stdSimplex_ext_eq' fun j ↦ by fin_cases j; rfl
  have hπ₁_j₀ : j₀ ≫ π₁ = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
    dsimp only [j₀, π₁]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I) ≫
        stdSimplex.isTerminalObj₀.from I) (𝟙 _)]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    have hid : (stdSimplex.{u}.map (𝟙 ⦋0⦌)) = 𝟙 (Δ[0] : SSet.{u}) :=
      CategoryTheory.Functor.map_id _ _
    rw [hid] at hNat
    exact hNat.trans (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
      (stdSimplex_ext_eq' fun j ↦ by fin_cases j <;> rfl))
  have hπ₁_j₁ : j₁ ≫ π₁ = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
    dsimp only [j₁, π₁]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I) ≫
        stdSimplex.isTerminalObj₀.from I) (𝟙 _)]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hid : (stdSimplex.{u}.map (𝟙 ⦋0⦌)) = 𝟙 (Δ[0] : SSet.{u}) :=
      CategoryTheory.Functor.map_id _ _
    rw [hid] at hNat
    exact hNat.trans (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
      (stdSimplex_ext_eq' fun j ↦ by fin_cases j <;> rfl))
  -- Key overlap lemmas.
  have hOver0 : ∀ {m : SimplexCategoryᵒᵖ} (a : (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).obj m)
      (b : I.obj m), j₀.app m a = ir.app m b →
      b = (SSet.const SSet.coherentIso.x₀ : J ⟶ I).app m (j₀.app m a) := by
    intro m a b hEq
    have h1 := congrArg (π₁.app m) hEq
    change (j₀ ≫ π₁).app m a = (ir ≫ π₁).app m b at h1
    rw [hπ₁_j₀, hπ₁_ir] at h1
    have ha_val : ((simplicialJoinStdIso 0 0).hom.app m a : (Δ[1] : SSet.{u}).obj m) =
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a) := by
      apply SSet.stdSimplex.ext; intro i
      have h2 := congrArg (fun f : (Δ[2] : SSet.{u}).obj m ↦ stdSimplex.asOrderHom f i) h1
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a) i) = 2 at h2
      have hA : (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a) i).val = 1 := by
        generalize hv : stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a) i = v
        rw [hv] at h2
        fin_cases v
        · exact absurd h2 (by decide)
        · rfl
      exact Fin.ext hA
    have ha_inr : a = (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app m
        ((stdSimplex.isTerminalObj₀.from _).app m a) := by
      apply ((simplicialJoinStdIso 0 0).app m).toEquiv.injective
      change (simplicialJoinStdIso 0 0).hom.app m a =
        (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom).app m _
      rw [simplicialJoinStdIso_inr]
      have hD0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
          (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
        stdSimplex_ext_eq' fun j ↦ by fin_cases j; rfl
      rw [hD0]; exact ha_val
    have hEq2 : ir.app m b = ir.app m ((SSet.const SSet.coherentIso.x₀).app m (j₀.app m a)) := by
      rw [← hEq, ha_inr]
      change (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ j₀).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a) =
        ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I) ≫ ir).app m
          ((stdSimplex.isTerminalObj₀.from J).app m
            (j₀.app m ((simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app m
              ((stdSimplex.isTerminalObj₀.from _).app m a))))
      dsimp only [j₀, ir]
      rw [simplicialJoinInr_naturality]
      congr 1
    exact hir_inj m hEq2
  have hOver1 : ∀ {m : SimplexCategoryᵒᵖ} (a : (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).obj m)
      (b : I.obj m), j₁.app m a = ir.app m b →
      b = (SSet.const SSet.coherentIso.x₁ : J ⟶ I).app m (j₁.app m a) := by
    intro m a b hEq
    have h1 := congrArg (π₁.app m) hEq
    change (j₁ ≫ π₁).app m a = (ir ≫ π₁).app m b at h1
    rw [hπ₁_j₁, hπ₁_ir] at h1
    have ha_val : ((simplicialJoinStdIso 0 0).hom.app m a : (Δ[1] : SSet.{u}).obj m) =
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a) := by
      apply SSet.stdSimplex.ext; intro i
      have h2 := congrArg (fun f : (Δ[2] : SSet.{u}).obj m ↦ stdSimplex.asOrderHom f i) h1
      change (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a) i) = 2 at h2
      have hA : (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a) i).val = 1 := by
        generalize hv : stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a) i = v
        rw [hv] at h2
        fin_cases v
        · exact absurd h2 (by decide)
        · rfl
      exact Fin.ext hA
    have ha_inr : a = (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app m
        ((stdSimplex.isTerminalObj₀.from _).app m a) := by
      apply ((simplicialJoinStdIso 0 0).app m).toEquiv.injective
      change (simplicialJoinStdIso 0 0).hom.app m a =
        (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom).app m _
      rw [simplicialJoinStdIso_inr]
      have hD0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
          (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
        stdSimplex_ext_eq' fun j ↦ by fin_cases j; rfl
      rw [hD0]; exact ha_val
    have hEq2 : ir.app m b = ir.app m ((SSet.const SSet.coherentIso.x₁).app m (j₁.app m a)) := by
      rw [← hEq, ha_inr]
      change (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ j₁).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a) =
        ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I) ≫ ir).app m
          ((stdSimplex.isTerminalObj₀.from J).app m
            (j₁.app m ((simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app m
              ((stdSimplex.isTerminalObj₀.from _).app m a))))
      dsimp only [j₁, ir]
      rw [simplicialJoinInr_naturality]
      congr 1
    exact hir_inj m hEq2
  have hDisj : ∀ {m : SimplexCategoryᵒᵖ} (a₀ a₁ : (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).obj m),
      j₀.app m a₀ = j₁.app m a₁ → False := by
    intro m a₀ a₁ hEq
    have h1 := congrArg (π₁.app m) hEq
    change (j₀ ≫ π₁).app m a₀ = (j₁ ≫ π₁).app m a₁ at h1
    rw [hπ₁_j₀, hπ₁_j₁] at h1
    have hA0 : ((simplicialJoinStdIso 0 0).hom.app m a₀ : (Δ[1] : SSet.{u}).obj m) =
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a₀) := by
      apply SSet.stdSimplex.ext; intro i
      have h2 := congrArg (fun f : (Δ[2] : SSet.{u}).obj m ↦ stdSimplex.asOrderHom f i) h1
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a₀) i) =
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a₁) i) at h2
      have hVal : (stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a₀) i).val = 1 := by
        generalize hv0 : stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a₀) i = v0
        generalize hv1 : stdSimplex.asOrderHom ((simplicialJoinStdIso 0 0).hom.app m a₁) i = v1
        rw [hv0, hv1] at h2
        fin_cases v0 <;> fin_cases v1
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · rfl
        · rfl
      exact Fin.ext hVal
    have ha₀_inr : a₀ = (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]).app m
        ((stdSimplex.isTerminalObj₀.from _).app m a₀) := by
      apply ((simplicialJoinStdIso 0 0).app m).toEquiv.injective
      change (simplicialJoinStdIso 0 0).hom.app m a₀ =
        (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom).app m _
      rw [simplicialJoinStdIso_inr]
      have hD0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
          (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
        stdSimplex_ext_eq' fun j ↦ by fin_cases j; rfl
      rw [hD0]; exact hA0
    have hInIr : j₀.app m a₀ = ir.app m ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I).app m
        ((stdSimplex.isTerminalObj₀.from _).app m a₀)) := by
      rw [ha₀_inr]
      change (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ j₀).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a₀) =
        ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I) ≫ ir).app m
          ((stdSimplex.isTerminalObj₀.from _).app m a₀)
      dsimp only [j₀, ir]
      rw [simplicialJoinInr_naturality]
    have hEq1 := hOver1 a₁ _ (hEq.symm.trans hInIr)
    have h0 := congrArg (I.map (SimplexCategory.const ⦋0⦌ m.unop 0).op) hEq1
    have hv (v : I _⦋0⦌) (y : (Δ[0] : SSet.{u}).obj m) :
        I.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ I).app m y) = v := by
      change (SSet.const v : (Δ[0] : SSet.{u}) ⟶ I).app (op ⦋0⦌)
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop 0).op y) = v
      exact const_app_zero v _
    have hvJ (v : I _⦋0⦌) (y : J.obj m) :
        I.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ((SSet.const v : J ⟶ I).app m y) = v := by
      change (SSet.const v : J ⟶ I).app (op ⦋0⦌) (J.map (SimplexCategory.const ⦋0⦌ m.unop 0).op y) = v
      exact const_app_zero v _
    exact coherentIso_x₀_ne_x₁
      ((hv SSet.coherentIso.x₀ ((stdSimplex.isTerminalObj₀.from _).app m a₀)).symm.trans
        (h0.trans (hvJ SSet.coherentIso.x₁ (j₁.app m a₁))))
  -- Build the subcomplex `S = range j₀ ⊔ range j₁ ⊔ range ir ⊆ J` and define `u : S ⟶ I`.
  classical
  let S : J.Subcomplex := (Subcomplex.range j₀ ⊔ Subcomplex.range j₁) ⊔ Subcomplex.range ir
  let uApp (m : SimplexCategoryᵒᵖ) (x : (S : SSet.{u}).obj m) : I.obj m :=
    if h : x.val ∈ (Subcomplex.range ir).obj m then
      Classical.choose h
    else if x.val ∈ (Subcomplex.range j₀).obj m then
      (SSet.const SSet.coherentIso.x₀ : J ⟶ I).app m x.val
    else
      (SSet.const SSet.coherentIso.x₁ : J ⟶ I).app m x.val
  have hu_ir (m : SimplexCategoryᵒᵖ) (b : I.obj m) (hx : ir.app m b ∈ S.obj m) :
      uApp m ⟨ir.app m b, hx⟩ = b := by
    have hmem : ir.app m b ∈ (Subcomplex.range ir).obj m := ⟨b, rfl⟩
    simp only [uApp, hmem, ↓reduceDIte]
    exact hir_inj m (Classical.choose_spec hmem)
  have hu_j₀ (m : SimplexCategoryᵒᵖ) (a : (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).obj m)
      (hx : j₀.app m a ∈ S.obj m) :
      uApp m ⟨j₀.app m a, hx⟩ = (SSet.const SSet.coherentIso.x₀ : J ⟶ I).app m (j₀.app m a) := by
    dsimp only [uApp]
    split_ifs with h1 h2
    · exact hOver0 a (Classical.choose h1) (Classical.choose_spec h1).symm
    · rfl
    · exact (h2 ⟨a, rfl⟩).elim
  have hu_j₁ (m : SimplexCategoryᵒᵖ) (a : (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).obj m)
      (hx : j₁.app m a ∈ S.obj m) :
      uApp m ⟨j₁.app m a, hx⟩ = (SSet.const SSet.coherentIso.x₁ : J ⟶ I).app m (j₁.app m a) := by
    dsimp only [uApp]
    split_ifs with h1 h2
    · exact hOver1 a (Classical.choose h1) (Classical.choose_spec h1).symm
    · exfalso; obtain ⟨a₀, ha₀⟩ := h2; exact hDisj a₀ a ha₀
    · rfl
  let u : (S : SSet.{u}) ⟶ I :=
    { app := fun m ↦ TypeCat.ofHom (uApp m)
      naturality := fun {m m'} φ ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, hx⟩
        change uApp m' ⟨J.map φ x, _⟩ = I.map φ (uApp m ⟨x, hx⟩)
        rcases hx with (⟨a₀, rfl⟩ | ⟨a₁, rfl⟩) | ⟨b, rfl⟩
        · have hNat : J.map φ (j₀.app m a₀) =
              j₀.app m' ((simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).map φ a₀) :=
            (ConcreteCategory.congr_hom (j₀.naturality φ) a₀).symm
          have hSub : (⟨J.map φ (j₀.app m a₀), S.map φ (Or.inl (Or.inl ⟨a₀, rfl⟩))⟩ : (S : SSet.{u}).obj m') =
              ⟨j₀.app m' ((simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).map φ a₀),
                Or.inl (Or.inl ⟨_, rfl⟩)⟩ := Subtype.ext hNat
          rw [hSub, hu_j₀, ← hNat, hu_j₀ m a₀]
          exact ConcreteCategory.congr_hom ((SSet.const SSet.coherentIso.x₀ : J ⟶ I).naturality φ) _
        · have hNat : J.map φ (j₁.app m a₁) =
              j₁.app m' ((simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).map φ a₁) :=
            (ConcreteCategory.congr_hom (j₁.naturality φ) a₁).symm
          have hSub : (⟨J.map φ (j₁.app m a₁), S.map φ (Or.inl (Or.inr ⟨a₁, rfl⟩))⟩ : (S : SSet.{u}).obj m') =
              ⟨j₁.app m' ((simplicialJoin (Δ[0] : SSet.{u}) Δ[0]).map φ a₁),
                Or.inl (Or.inr ⟨_, rfl⟩)⟩ := Subtype.ext hNat
          rw [hSub, hu_j₁, ← hNat, hu_j₁ m a₁]
          exact ConcreteCategory.congr_hom ((SSet.const SSet.coherentIso.x₁ : J ⟶ I).naturality φ) _
        · have hNat : J.map φ (ir.app m b) = ir.app m' (I.map φ b) :=
            (ConcreteCategory.congr_hom (ir.naturality φ) b).symm
          have hSub : (⟨J.map φ (ir.app m b), S.map φ (Or.inr ⟨b, rfl⟩)⟩ : (S : SSet.{u}).obj m') =
              ⟨ir.app m' (I.map φ b), Or.inr ⟨_, rfl⟩⟩ := Subtype.ext hNat
          rw [hSub, hu_ir, hu_ir m b] }
  have hSq : CommSq u S.ι (terminal.from I) (terminal.from J) :=
    ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty S.ι (terminal.from I) :=
    SSet.coherentIso.rlp_terminal_from S.ι inferInstance
  let : hSq.HasLift := HasLiftingProperty.sq_hasLift hSq
  refine ⟨hSq.lift, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro b
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app hSq.fac_left m)
      ⟨ir.app m b, Or.inr ⟨b, rfl⟩⟩
    exact hL.trans (hu_ir m b _)
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro a
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app hSq.fac_left m)
      ⟨j₀.app m a, Or.inl (Or.inl ⟨a, rfl⟩)⟩
    exact hL.trans ((hu_j₀ m a _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.comp_const j₀ SSet.coherentIso.x₀) m) a))
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro a
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app hSq.fac_left m)
      ⟨j₁.app m a, Or.inl (Or.inr ⟨a, rfl⟩)⟩
    exact hL.trans ((hu_j₁ m a _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.comp_const j₁ SSet.coherentIso.x₁) m) a))

end CoherentHelpers

/-! ### Section 2: Categorical-equivalence invariance of `IsExactPointedPair` -/

section CategoricalEquivalenceInvariance

/-- Every categorical equivalence preserves `IsExactPointedPair`. -/
theorem IsExactPointedPair.map_of_categoricalEquivalences {D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] {F : D ⟶ E} (hF : categoricalEquivalences F)
    {t : D _⦋0⦌} {A B C : PointedVertex D t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) :
    IsExactPointedPair (α.map F) (β.map F) :=
  h.map
    (fun q hq ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq)
    (fun _ q hq _ ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq)
    (fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq)

/-- Rebase a pointed vertex along a basepoint edge `u : Edge t' t`. -/
private abbrev rebaseVertex {D : SSet.{u}} [D.Quasicategory] {t' t : D _⦋0⦌}
    (u : Edge t' t) (A : PointedVertex D t) : PointedVertex D t' where
  obj := A.obj
  point := (exists_edge_of_homotopyCategory_hom (homMk u ≫ homMk A.point)).choose

private theorem rebaseVertex_point {D : SSet.{u}} [D.Quasicategory] {t' t : D _⦋0⦌}
    (u : Edge t' t) (A : PointedVertex D t) :
    homMk (rebaseVertex u A).point = homMk u ≫ homMk A.point :=
  (exists_edge_of_homotopyCategory_hom (homMk u ≫ homMk A.point)).choose_spec

private def rebaseMorphism {D : SSet.{u}} [D.Quasicategory] {t' t : D _⦋0⦌}
    (u : Edge t' t) {A B : PointedVertex D t} (α : PointedMorphism A B) :
    PointedMorphism (rebaseVertex u A) (rebaseVertex u B) where
  edge := α.edge
  pointed := by
    rw [rebaseVertex_point, rebaseVertex_point, Category.assoc, α.pointed]

private theorem cylinder_naturality_square_edges' {D : SSet.{u}} [D.Quasicategory]
    {a0 a1 b0 b1 : D _⦋0⦌}
    (Eleft : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (f0 : Edge a0 b0) (f1 : Edge a1 b1) (gA : Edge a0 a1) (gB : Edge b0 b1)
    (hE0 : SSet.ι₀ ≫ Eleft = SSet.yonedaEquiv.symm f0.edge)
    (hE1 : SSet.ι₁ ≫ Eleft = SSet.yonedaEquiv.symm f1.edge)
    (hgA : gA.edge = HigherToposTheory.cylinderEdge Eleft (MonomorphismCriteria.iv (0 : Fin 2)))
    (hgB : gB.edge = HigherToposTheory.cylinderEdge Eleft (MonomorphismCriteria.iv (1 : Fin 2))) :
    homMk f0 ≫ homMk gB = homMk gA ≫ homMk f1 := by
  let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := MonomorphismCriteria.iv (0 : Fin 2)
  let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := MonomorphismCriteria.iv (1 : Fin 2)
  let hId : Edge (X := (Δ[1] : SSet.{u})) v0 v1 :=
    ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      by change (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)) = v0
         rw [← stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2), Category.comp_id,
           stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const],
      by change (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _)) = v1
         rw [← stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 2), Category.comp_id,
           stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]⟩
  have hNat := RelativeHomotopyBoundary.cylinder_naturality_square Eleft hE0 hE1 hId
  have h0Eq : (hId.map (SSet.yonedaEquiv.symm f0.edge)).edge = f0.edge := by
    rw [Edge.map_edge]
    show (SSet.yonedaEquiv.symm f0.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have h1Eq : (hId.map (SSet.yonedaEquiv.symm f1.edge)).edge = f1.edge := by
    rw [Edge.map_edge]
    show (SSet.yonedaEquiv.symm f1.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hSrc0 : (SSet.yonedaEquiv.symm f0.edge).app (op ⦋0⦌) v0 = a0 :=
    ((hId.map (SSet.yonedaEquiv.symm f0.edge)).src_eq.symm.trans (congrArg (D.δ 1) h0Eq)).trans f0.src_eq
  have hTgt0 : (SSet.yonedaEquiv.symm f0.edge).app (op ⦋0⦌) v1 = b0 :=
    ((hId.map (SSet.yonedaEquiv.symm f0.edge)).tgt_eq.symm.trans (congrArg (D.δ 0) h0Eq)).trans f0.tgt_eq
  have hSrc1 : (SSet.yonedaEquiv.symm f1.edge).app (op ⦋0⦌) v0 = a1 :=
    ((hId.map (SSet.yonedaEquiv.symm f1.edge)).src_eq.symm.trans (congrArg (D.δ 1) h1Eq)).trans f1.src_eq
  have hTgt1 : (SSet.yonedaEquiv.symm f1.edge).app (op ⦋0⦌) v1 = b1 :=
    ((hId.map (SSet.yonedaEquiv.symm f1.edge)).tgt_eq.symm.trans (congrArg (D.δ 0) h1Eq)).trans f1.tgt_eq
  have key : ∀ {u0 u1 w0 w1 u0' u1' w0' w1' : D _⦋0⦌}
      (hu0 : u0 = u0') (hu1 : u1 = u1') (hw0 : w0 = w0') (hw1 : w1 = w1')
      (p0 : Edge u0 w0) (p1 : Edge u1 w1) (qA : Edge u0 u1) (qB : Edge w0 w1)
      (p0' : Edge u0' w0') (p1' : Edge u1' w1') (qA' : Edge u0' u1') (qB' : Edge w0' w1'),
      p0.edge = p0'.edge → p1.edge = p1'.edge → qA.edge = qA'.edge → qB.edge = qB'.edge →
      homMk p0 ≫ homMk qB = homMk qA ≫ homMk p1 →
      homMk p0' ≫ homMk qB' = homMk qA' ≫ homMk p1' := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl p0 p1 qA qB p0' p1' qA' qB' hp0 hp1 hqA hqB hN
    rw [← Edge.ext hp0, ← Edge.ext hp1, ← Edge.ext hqA, ← Edge.ext hqB]
    exact hN
  exact key hSrc0 hSrc1 hTgt0 hTgt1
    (hId.map (SSet.yonedaEquiv.symm f0.edge))
    (hId.map (SSet.yonedaEquiv.symm f1.edge))
    (RelativeHomotopyBoundary.cylinderCompEdge Eleft hE0 hE1 v0)
    (RelativeHomotopyBoundary.cylinderCompEdge Eleft hE0 hE1 v1)
    f0 f1 gA gB h0Eq h1Eq hgA.symm hgB.symm hNat

set_option maxHeartbeats 1200000 in
/-- Rebasing a pointed pair along an isomorphism of basepoints `u : Edge t' t` preserves
`IsExactPointedPair`. -/
private theorem isExactPointedPair_rebase {D : SSet.{u}} [D.Quasicategory] {t' t : D _⦋0⦌}
    (u : Edge t' t) [IsIso (homMk u)] {A B C : PointedVertex D t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) :
    IsExactPointedPair (rebaseMorphism u α) (rebaseMorphism u β) := by
  obtain ⟨K₀, αBar, hFac, hEpi⟩ := h
  obtain ⟨uInv, huInv⟩ : ∃ uInv : Edge t t', homMk uInv = inv (homMk u) :=
    exists_edge_of_homotopyCategory_hom (inv (homMk u))
  have hInvIso : IsIso (homMk uInv) := by rw [huInv]; infer_instance
  -- Build an equivalence cylinder `ε : Λ[2, 2] ⊗ Δ[1] ⟶ D` from `(β, C.point)` to `(β, u ≫ C.point)`.
  let sq₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D := fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm β.edge.edge
  have hsq₁_0 : SSet.ι₀ ≫ sq₁ = SSet.yonedaEquiv.symm β.edge.edge := by
    dsimp only [sq₁]; rw [SSet.ι₀_fst_assoc]
  have hsq₁_1 : SSet.ι₁ ≫ sq₁ = SSet.yonedaEquiv.symm β.edge.edge := by
    dsimp only [sq₁]; rw [SSet.ι₁_fst_assoc]
  obtain ⟨σ₂, hσ₂_0', hσ₂_t', hσ₂_b', hσ₂_1'⟩ :=
    DisjointCoproductPullback.exists_square_of_commuting_edges C.point uInv (Edge.id C.obj)
      (rebaseVertex u C).point (by
        rw [rebaseVertex_point, huInv, HomotopyCategory.homMk_id, Category.comp_id,
          IsIso.inv_hom_id_assoc])
  have hSideEqs :
      (DisjointCoproductPullback.upperSide = (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.bottomSide = (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.leftSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))) ∧
      (DisjointCoproductPullback.rightSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl))
  have hσ₂_0 : SSet.ι₀ ≫ σ₂ = SSet.yonedaEquiv.symm C.point.edge := hSideEqs.1 ▸ hσ₂_0'
  have hσ₂_1 : SSet.ι₁ ≫ σ₂ = SSet.yonedaEquiv.symm (rebaseVertex u C).point.edge := hSideEqs.2.1 ▸ hσ₂_1'
  have hσ₂_t : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ₂ =
      SSet.yonedaEquiv.symm uInv.edge := hSideEqs.2.2.1 ▸ hσ₂_t'
  have hσ₂_b : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ₂ =
      SSet.yonedaEquiv.symm (Edge.id C.obj).edge := hSideEqs.2.2.2 ▸ hσ₂_b'
  have hPushCyl : IsPushout
      (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u}))
      (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u}))
      (SSet.horn₂₂.ι₀₂ ▷ (Δ[1] : SSet.{u}))
      (SSet.horn₂₂.ι₁₂ ▷ (Δ[1] : SSet.{u})) :=
    SSet.horn₂₂.isPushout.map (MonoidalCategory.tensorRight (Δ[1] : SSet.{u}))
  have hAgree : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ sq₁ =
      (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ σ₂ := by
    have hL : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ sq₁ =
        snd _ _ ≫ SSet.yonedaEquiv.symm (Edge.id C.obj).edge := by
      dsimp only [sq₁]
      rw [← Category.assoc, whiskerRight_fst, Category.assoc]
      have hD0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm β.edge.edge = SSet.const C.obj := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact β.edge.tgt_eq
      rw [hD0, SSet.comp_const, yonedaEquiv_symm_edge_id, SSet.comp_const]
    have hR : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫ σ₂ =
        snd _ _ ≫ SSet.yonedaEquiv.symm (Edge.id C.obj).edge := by
      have hEq : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) =
          snd (Δ[0] : SSet.{u}) Δ[1] ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        · simp
      rw [hEq, Category.assoc, hσ₂_b]
    exact hL.trans hR.symm
  let ε : (Λ[2, 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D := hPushCyl.desc sq₁ σ₂ hAgree
  have hε₀ : SSet.ι₀ ≫ ε = RelativeHomotopyBoundary.cospanEdges β.edge C.point := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hPushCyl.inl_desc, hsq₁_0,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hPushCyl.inr_desc, hσ₂_0,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
  have hε₁ : SSet.ι₁ ≫ ε = RelativeHomotopyBoundary.cospanEdges (rebaseMorphism u β).edge
      (rebaseVertex u C).point := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hPushCyl.inl_desc, hsq₁_1,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inl_desc]; rfl
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hPushCyl.inr_desc, hσ₂_1,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
  have hεEq : IsEquivalenceCylinder ε := by
    rw [isEquivalenceCylinder_iff]
    intro v
    have hV : (∃ j : Fin 2, v = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ∨
        (∃ j : Fin 2, v = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
      have hS := Limits.Types.jointly_surjective_of_isColimit
        (Limits.isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
          SSet.horn₂₂.isPushout.isColimit) v
      obtain ⟨k, y, hy⟩ := hS
      cases k with
      | none => exact Or.inl ⟨1, by
          change SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) y) = v at hy
          rw [← hy]; congr 1; apply stdSimplex.obj₀Equiv.injective
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (stdSimplex.obj₀Equiv y) = 1
          rw [Fin.eq_zero (stdSimplex.obj₀Equiv y)]; rfl⟩
      | some w => cases w with
        | left => exact Or.inl ⟨stdSimplex.obj₀Equiv y, by
            change SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) y = v at hy
            rw [← hy, Equiv.symm_apply_apply]⟩
        | right => exact Or.inr ⟨stdSimplex.obj₀Equiv y, by
            change SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) y = v at hy
            rw [← hy, Equiv.symm_apply_apply]⟩
    rcases hV with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hE : cylinderEdge ε (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
          (Edge.id (if j = 0 then B.obj else C.obj)).edge := by
        dsimp only [cylinderEdge]
        have hc : (SSet.const (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :
            (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ SSet.horn₂₂.ι₀₂ :=
          (SSet.const_comp _ _).symm
        rw [hc, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc,
          hPushCyl.inl_desc]
        dsimp only [sq₁]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
        have hEnd : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
            SSet.yonedaEquiv.symm β.edge.edge =
            SSet.const (if j = 0 then B.obj else C.obj) := by
          match j with
          | ⟨0, _⟩ =>
            simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
            rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]),
              ← stdSimplex.δ_one_eq_const, Category.assoc]
            have hD1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm β.edge.edge =
                SSet.const B.obj := by
              apply SSet.yonedaEquiv.injective
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
              exact β.edge.src_eq
            rw [hD1, SSet.comp_const]
          | ⟨1, _⟩ =>
            simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
            rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]),
              ← stdSimplex.δ_zero_eq_const, Category.assoc]
            have hD0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm β.edge.edge =
                SSet.const C.obj := by
              apply SSet.yonedaEquiv.injective
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
              exact β.edge.tgt_eq
            rw [hD0, SSet.comp_const]
        rw [hEnd, ← yonedaEquiv_symm_edge_id, Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq (Edge.id _) _ (by rw [Edge.mk'_edge, hE])
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    · have hE : cylinderEdge ε (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
          SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ σ₂) := by
        dsimp only [cylinderEdge]
        have hc : (SSet.const (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :
            (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ SSet.horn₂₂.ι₁₂ :=
          (SSet.const_comp _ _).symm
        rw [hc, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc,
          hPushCyl.inr_desc]
      match j with
      | ⟨0, _⟩ =>
        rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl] at hE ⊢
        rw [hσ₂_t, Equiv.apply_symm_apply] at hE
        exact isIso_homMk_of_edge_eq uInv _ (by rw [Edge.mk'_edge, hE]) hInvIso
      | ⟨1, _⟩ =>
        rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl] at hE ⊢
        rw [hσ₂_b, Equiv.apply_symm_apply] at hE
        exact isIso_homMk_of_edge_eq (Edge.id C.obj) _ (by rw [Edge.mk'_edge, hE])
          (by rw [HomotopyCategory.homMk_id]; infer_instance)
  let i : (Λ[2, 2] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  have hInrK₀ : i ≫ arrowCoherentSquare K₀.square = RelativeHomotopyBoundary.cospanEdges β.edge C.point := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [(RelativeHomotopyBoundary.arrowCoherentSquare_cospan_legs K₀.square).1, K₀.bottom_eq,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inl_desc]
    · rw [(RelativeHomotopyBoundary.arrowCoherentSquare_cospan_legs K₀.square).2, K₀.right_eq,
        RelativeHomotopyBoundary.cospanEdges, SSet.horn₂₂.isPushout.inr_desc]
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      i (arrowCoherentSquare K₀.square) ε (hε₀.trans hInrK₀.symm)
      ((isIso_homMk_iff_nonempty_invStruct _).1 hεEq)
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  let q' : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D := SSet.ι₁ ≫ E
  have hq'Lim : IsLimitDiagram q' :=
    (HigherToposTheory.limitDiagram_iff_of_equivalenceCylinder E hE).1 (hE₀.symm ▸
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram K₀.square).1 K₀.isCartesian)
  have hq'Base : i ≫ q' = RelativeHomotopyBoundary.cospanEdges (rebaseMorphism u β).edge
      (rebaseVertex u C).point := by
    dsimp only [q']; rw [← SSet.ι₁_comp_assoc, hEbase, hε₁]
  let K' : RelativeHomotopyBoundary.KernelSquare (rebaseMorphism u β) :=
    RelativeHomotopyBoundary.kernelSquareOfLimitCone (rebaseMorphism u β) q' hq'Lim hq'Base
  let leftLeg : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      horn22LeftConeIsoSquare.inv
  let Eleft : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D := (leftLeg ▷ (Δ[1] : SSet.{u})) ≫ E
  have hEleft₀ : SSet.ι₀ ≫ Eleft = SSet.yonedaEquiv.symm K₀.inclusion.edge := by
    dsimp only [Eleft, leftLeg]
    rw [SSet.ι₀_comp_assoc, hE₀, arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
      Category.assoc, Iso.inv_hom_id_assoc, ← arrowVertexEquiv_δ_comp K₀.square 1, K₀.left_eq]
  have hEleft₁ : SSet.ι₁ ≫ Eleft = SSet.yonedaEquiv.symm K'.inclusion.edge := by
    dsimp only [Eleft, leftLeg]
    rw [SSet.ι₁_comp_assoc]
    have hArrow : arrowCoherentSquare K'.square = q' := by
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change horn22LeftConeIsoSquare.hom ≫ uncurry (curry (horn22LeftConeIsoSquare.inv ≫ q')) = q'
      rw [uncurry_curry, Iso.hom_inv_id_assoc]
    change (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
      horn22LeftConeIsoSquare.inv) ≫ q' = SSet.yonedaEquiv.symm K'.inclusion.edge
    rw [← hArrow, arrowCoherentSquare_eq_horn22LeftConeIsoSquare, Category.assoc,
      Iso.inv_hom_id_assoc, ← arrowVertexEquiv_δ_comp K'.square 1, K'.left_eq]
  let v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let eKraw := RelativeHomotopyBoundary.cylinderCompEdge Eleft hEleft₀ hEleft₁ v0
  let eBraw := RelativeHomotopyBoundary.cylinderCompEdge Eleft hEleft₀ hEleft₁ v1
  have hEdgeApp0 {u₁ u₂ : D _⦋0⦌} (p : Edge u₁ u₂) :
      (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v0 = u₁ := by
    have h1 : (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v0 =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact p.src_eq
  have hEdgeApp1 {u₁ u₂ : D _⦋0⦌} (p : Edge u₁ u₂) :
      (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v1 = u₂ := by
    have h1 : (SSet.yonedaEquiv.symm p.edge : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) v1 =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact p.tgt_eq
  let eK : Edge K₀.obj K'.obj := ⟨eKraw.edge, eKraw.src_eq.trans (hEdgeApp0 K₀.inclusion),
    eKraw.tgt_eq.trans (hEdgeApp0 K'.inclusion)⟩
  let eB_edge : Edge B.obj B.obj := ⟨eBraw.edge, eBraw.src_eq.trans (hEdgeApp1 K₀.inclusion),
    eBraw.tgt_eq.trans (hEdgeApp1 K'.inclusion)⟩
  let : IsIso (homMk eK) := by
    have hEq := (isEquivalenceCylinder_iff E).1 hE (leftLeg.app (op ⦋0⦌) v0)
    have hEd : eK.edge = cylinderEdge E (leftLeg.app (op ⦋0⦌) v0) := by
      change cylinderEdge Eleft v0 = _
      dsimp only [Eleft, cylinderEdge]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact isIso_homMk_of_edge_eq _ _ (by rw [Edge.mk'_edge, hEd]) hEq
  have heBEq : eB_edge.edge = (Edge.id B.obj).edge := by
    change cylinderEdge Eleft v1 = (Edge.id B.obj).edge
    have hV1 : leftLeg.app (op ⦋0⦌) v1 =
        i.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) v0) := by
      apply (horn22LeftConeIsoSquare.app (op ⦋0⦌)).toEquiv.injective
      change ((leftLeg ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v1) =
        ((SSet.horn₂₂.ι₀₂ ≫ i ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v0)
      dsimp only [leftLeg]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hSqI : SSet.horn₂₂.ι₀₂ ≫ i ≫ horn22LeftConeIsoSquare.hom =
          lift (SSet.const (MonomorphismCriteria.iv (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
        have h1 := (RelativeHomotopyBoundary.arrowCoherentSquare_cospan_legs
          (curry (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])))).1
        rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, uncurry_curry, Category.comp_id] at h1
        rw [MonomorphismCriteria.curry_arrowEndpoint_eq _ 1, uncurry_curry, Category.comp_id] at h1
        exact h1
      rw [hSqI]
      apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; decide)
    dsimp only [Eleft, cylinderEdge]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, hV1,
      ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hEbase,
      ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc,
      hPushCyl.inl_desc]
    dsimp only [sq₁]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
    have hB : (SSet.const v0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm β.edge.edge =
        SSet.const B.obj := by
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← stdSimplex.δ_one_eq_const,
        Category.assoc]
      have hD1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm β.edge.edge = SSet.const B.obj := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact β.edge.src_eq
      rw [hD1, SSet.comp_const]
    rw [hB, ← yonedaEquiv_symm_edge_id, Equiv.apply_symm_apply]
  have hSqK : homMk K₀.inclusion = homMk eK ≫ homMk K'.inclusion := by
    have hStep := cylinder_naturality_square_edges' Eleft K₀.inclusion K'.inclusion eK eB_edge
      hEleft₀ hEleft₁ rfl rfl
    rw [Edge.ext heBEq, HomotopyCategory.homMk_id, Category.comp_id] at hStep
    exact hStep
  obtain ⟨αBar', hαBar'⟩ := exists_edge_of_homotopyCategory_hom (homMk αBar ≫ homMk eK)
  refine ⟨K', αBar', ?_, ?_⟩
  · change homMk αBar' ≫ homMk K'.inclusion = homMk α.edge
    rw [hαBar', Category.assoc, ← hSqK, hFac]
  · exact (isEffectiveEpimorphism_iff_of_iso_square αBar αBar' (Iso.refl _) (asIso (homMk eK))
      (by simp [hαBar'])).1 hEpi

/-- `IsLocalizationMorphism (truncatedObjectProperty 0 _)` is preserved by any categorical
equivalence. -/
private theorem isLocalizationMorphism_zero_map_of_categoricalEquivalences {D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] {F : D ⟶ E} (hF : categoricalEquivalences F)
    {a b : D _⦋0⦌} (e : Edge a b)
    (he : IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm e.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 E) (SSet.yonedaEquiv.symm (e.map F).edge) := by
  have hEq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF
  let : (mapHomotopyCategory F).IsEquivalence := hEq.isEquivalence_mapHomotopyCategory
  rw [isLocalizationMorphism_zero_iff_bijective] at he ⊢
  refine ⟨(isTruncatedObject_iff_of_categoricalEquivalence hF b).2 he.1, fun z hz ↦ ?_⟩
  obtain ⟨w, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F) (HomotopyCategory.mk z)
  induction w using SSet.HomotopyCategory.rec with
  | mk w =>
    change (mapHomotopyCategory F).obj (HomotopyCategory.mk w) ≅ HomotopyCategory.mk z at i
    have hw : IsTruncatedObject 0 w :=
      (isTruncatedObject_iff_of_categoricalEquivalence hF w).1
        ((isTruncatedObject_iff_of_iso i 0).2 hz)
    let eHom : ((mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶ HomotopyCategory.mk z) ≃
        ((mapHomotopyCategory F).obj (HomotopyCategory.mk a) ⟶ HomotopyCategory.mk z) :=
      ((Iso.homCongr (Iso.refl _) i.symm).trans
        (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory F)).homEquiv.symm).trans <|
      (Equiv.ofBijective _ (he.2 w hw)).trans <|
      ((Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory F)).homEquiv.trans
        (Iso.homCongr (Iso.refl _) i))
    have hEqFun : (fun s : (mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶ HomotopyCategory.mk z ↦
        (mapHomotopyCategory F).map (homMk e) ≫ s) = eHom := by
      funext s
      simp only [eHom, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
        Category.id_comp, Equiv.ofBijective_apply, Functor.FullyFaithful.homEquiv_apply,
        Functor.FullyFaithful.homEquiv_symm_apply, Iso.symm_hom, Functor.map_comp,
        Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change Function.Bijective (fun s : (mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶
      HomotopyCategory.mk z ↦ (mapHomotopyCategory F).map (homMk e) ≫ s)
    rw [hEqFun]
    exact eHom.bijective

end CategoricalEquivalenceInvariance

/-! ### Section 3: Equivalence-square transport for `RelativeHomotopySeq` -/

section EquivalenceSquareTransport

set_option maxHeartbeats 3200000 in
/-- One direction of equivalence-square transport: given `Hcoh : Δ[1] ⊗ coherentIso ⟶ C`
connecting `f` (at `x₀`) to `f'` (at `x₁`), exactness of `S : RelativeHomotopySeq f`
implies exactness of `S' : RelativeHomotopySeq f'`. -/
private theorem exactness_of_coherentSquare {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {f' : Edge x' y'}
    (Hcoh : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ C)
    (h₀ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) ≫ Hcoh =
      SSet.yonedaEquiv.symm f.edge)
    (h₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) ≫ Hcoh =
      SSet.yonedaEquiv.symm f'.edge)
    (S : RelativeHomotopySeq f) (S' : RelativeHomotopySeq f')
    (hExact : (∀ n, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
      (∀ n, IsExactPointedPair (S.δMap n) (S.iMap n)) ∧
      (∀ n, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n))) :
    (∀ n, IsExactPointedPair (S'.iMap n) (S'.jMap n)) ∧
    (∀ n, IsExactPointedPair (S'.δMap n) (S'.iMap n)) ∧
    (∀ n, IsExactPointedPair (S'.jMap (n + 1)) (S'.δMap n)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let I := SSet.coherentIso.{u}
  have hLA0 : leftAnodyneExtensions (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I) :=
    SSet.coherentIso.sourceInclusion_eq_const ▸ leftAnodyneExtensions_coherentSource
  have hLA1 : leftAnodyneExtensions (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I) :=
    leftAnodyneExtensions_coherentTarget
  -- Base coherent-iso slice `C_{/Hcoh₀}` with trivial Kan fibrations `r₀ : C_{/Hcoh₀} ⟶ C_{/x}` and `r₁ : C_{/Hcoh₀} ⟶ C_{/x'}`.
  let Hcoh₀ : I ⟶ C := lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 I) ≫ Hcoh
  let : (simplicialOvercategory Hcoh₀).Quasicategory := quasicategory_simplicialOvercategory _
  have hHcoh₀_x₀ : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I) ≫ Hcoh₀ = SSet.const x := by
    dsimp only [Hcoh₀]
    rw [← Category.assoc]
    have hL : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 I) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const, Category.comp_id]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const]
    rw [hL, Category.assoc, h₀, const_zero_comp_edge]
  have hHcoh₀_x₁ : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I) ≫ Hcoh₀ = SSet.const x' := by
    dsimp only [Hcoh₀]
    rw [← Category.assoc]
    have hL : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 I) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const, Category.comp_id]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const]
    rw [hL, Category.assoc, h₁, const_zero_comp_edge]
  let r₀ : simplicialOvercategory Hcoh₀ ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    simplicialOvercategoryRestrict (SSet.const SSet.coherentIso.x₀) hHcoh₀_x₀
  let r₁ : simplicialOvercategory Hcoh₀ ⟶ simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ C) :=
    simplicialOvercategoryRestrict (SSet.const SSet.coherentIso.x₁) hHcoh₀_x₁
  have hr₀_triv : trivialKanFibrations r₀ :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (SSet.const SSet.coherentIso.x₀) hLA0 hHcoh₀_x₀
  have hr₁_triv : trivialKanFibrations r₁ :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (SSet.const SSet.coherentIso.x₁) hLA1 hHcoh₀_x₁
  have hr₀_cat : categoricalEquivalences r₀ := categoricalEquivalences_of_trivialKanFibrations hr₀_triv
  have hr₁_cat : categoricalEquivalences r₁ := categoricalEquivalences_of_trivialKanFibrations hr₁_triv
  -- Choose a strict section `s₀ : C_{/x} ⟶ C_{/Hcoh₀}` of the trivial Kan fibration `r₀`.
  let bot0 : SSet.{u} := ((⊥ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Subcomplex) : SSet.{u})
  have hSqSec : CommSq (SSet.Subcomplex.isInitialBot.to (simplicialOvercategory Hcoh₀))
      (⊥ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Subcomplex).ι
      r₀ (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let : HasLiftingProperty
      (⊥ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Subcomplex).ι r₀ :=
    (trivialKanFibrations_eq_rlp_monomorphisms.le r₀ hr₀_triv) _ inferInstance
  let : hSqSec.HasLift := HasLiftingProperty.sq_hasLift hSqSec
  let s₀ : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶ simplicialOvercategory Hcoh₀ :=
    hSqSec.lift
  have hs₀r₀ : s₀ ≫ r₀ = 𝟙 _ := hSqSec.fac_right
  have hs₀_cat : categoricalEquivalences s₀ :=
    categoricalEquivalences.of_postcomp s₀ r₀ hr₀_cat
      (hs₀r₀.symm ▸ categoricalEquivalences.id_mem _)
  let Φ : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialOvercategory (SSet.const x' : (Δ[0] : SSet.{u}) ⟶ C) := s₀ ≫ r₁
  have hΦ_cat : categoricalEquivalences Φ := categoricalEquivalences.comp_mem _ _ hs₀_cat hr₁_cat
  -- Equivalence of homotopy categories: natural iso `ε_r₀ : ho(r₀) ⋙ ho(s₀) ≅ 𝟙 ho(C_{/Hcoh₀})`.
  have hr₀_eq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r₀).2 hr₀_cat
  let : (mapHomotopyCategory r₀).IsEquivalence := hr₀_eq.isEquivalence_mapHomotopyCategory
  let hS0R0 : mapHomotopyCategory s₀ ⋙ mapHomotopyCategory r₀ = 𝟭 _ := by
    rw [← mapHomotopyCategory_comp_eq, hs₀r₀]
    exact congrArg (·.toFunctor) (SSet.hoFunctor.map_id _)
  let ηR0 : mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀ ≅ 𝟭 _ :=
    NatIso.ofComponents (fun W ↦ (mapHomotopyCategory r₀).preimageIso
      (eqToIso (Functor.congr_obj hS0R0 ((mapHomotopyCategory r₀).obj W)))) (by
      intro U V g
      apply (mapHomotopyCategory r₀).map_injective
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, eqToIso.hom]
      have hNat := Functor.congr_hom hS0R0 ((mapHomotopyCategory r₀).map g)
      simp only [Functor.comp_map, Functor.id_map] at hNat
      rw [hNat, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  -- Helper: for any shape `π : K ⟶ Δ[1]` and `v₀ : K₀` with `π(v₀) = 0`, we get a canonical
  -- diagram `C_{/f_π} <--R₀-- C_{/Hcoh_π} --R₁--> C_{/f'_π}` over `C_{/x} <--r₀-- C_{/Hcoh₀} --r₁--> C_{/x'}`.
  obtain ⟨γCoh, hγ_inr, hγ_0, hγ_1⟩ := exists_coneEdgeCoherent.{u}
  let HcohDiag {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) : K ⊗ I ⟶ C := (π ▷ I) ≫ Hcoh
  have hHcohDiag_0 {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ HcohDiag π = edgeDiagram f π := by
    dsimp only [HcohDiag, edgeDiagram]
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
    have hL : lift π (SSet.const SSet.coherentIso.x₀) =
        π ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, SSet.comp_const]
    rw [hL, Category.assoc, h₀]
  have hHcohDiag_1 {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ HcohDiag π = edgeDiagram f' π := by
    dsimp only [HcohDiag, edgeDiagram]
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
    have hL : lift π (SSet.const SSet.coherentIso.x₁) =
        π ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, SSet.comp_const]
    rw [hL, Category.assoc, h₁]
  have hHcohDiag_v0 {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) (v₀ : K _⦋0⦌)
      (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
      lift (SSet.const v₀) (𝟙 I) ≫ HcohDiag π = Hcoh₀ := by
    dsimp only [HcohDiag, Hcoh₀]
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, hv₀]
  let R₀ {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
      simplicialOvercategory (HcohDiag π) ⟶ simplicialOvercategory (edgeDiagram f π) :=
    simplicialOvercategoryRestrict (lift (𝟙 K) (SSet.const SSet.coherentIso.x₀)) (hHcohDiag_0 π)
  let R₁ {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
      simplicialOvercategory (HcohDiag π) ⟶ simplicialOvercategory (edgeDiagram f' π) :=
    simplicialOvercategoryRestrict (lift (𝟙 K) (SSet.const SSet.coherentIso.x₁)) (hHcohDiag_1 π)
  let evH {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) (v₀ : K _⦋0⦌)
      (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
      simplicialOvercategory (HcohDiag π) ⟶ simplicialOvercategory Hcoh₀ :=
    simplicialOvercategoryRestrict (lift (SSet.const v₀) (𝟙 I)) (hHcohDiag_v0 π v₀ hv₀)
  have hR₀_triv {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) : trivialKanFibrations (R₀ π) :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (lift (𝟙 K) (SSet.const SSet.coherentIso.x₀))
      (leftAnodyne_coherent_endpoint K SSet.coherentIso.x₀ hLA0) (hHcohDiag_0 π)
  have hR₁_triv {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) : trivialKanFibrations (R₁ π) :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (lift (𝟙 K) (SSet.const SSet.coherentIso.x₁))
      (leftAnodyne_coherent_endpoint K SSet.coherentIso.x₁ hLA1) (hHcohDiag_1 π)
  -- Strict commutativity of `R₀`, `R₁` with `evH`, `r₀`, `r₁`.
  have hEv0 {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) (v₀ : K _⦋0⦌)
      (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
      evH π v₀ hv₀ ≫ r₀ = R₀ π ≫ simplicialOvercategoryRestrict (SSet.const v₀)
        (const_edgeDiagram_eq f v₀ hv₀) := by
    dsimp only [evH, r₀, R₀]
    rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
    apply simplicialOvercategoryRestrict_congr
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hEv1 {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) (v₀ : K _⦋0⦌)
      (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
      evH π v₀ hv₀ ≫ r₁ = R₁ π ≫ simplicialOvercategoryRestrict (SSet.const v₀)
        (const_edgeDiagram_eq f' v₀ hv₀) := by
    dsimp only [evH, r₁, R₁]
    rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
    apply simplicialOvercategoryRestrict_congr
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  -- Basepoint edge `γBase : c0Base ⟶ c1Base` in `C_{/Hcoh₀}` between two final objects!
  let γBaseJoin : simplicialJoin (Δ[1] : SSet.{u}) I ⟶ C :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) γCoh ≫ Hcoh
  have hγBase_inr : simplicialJoinInr (Δ[1] : SSet.{u}) I ≫ γBaseJoin = Hcoh₀ := by
    dsimp only [γBaseJoin, Hcoh₀]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      exact hγ_inr
  let γBaseMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory Hcoh₀ :=
    (simplicialOvercategoryHomEquiv Hcoh₀ Δ[1]).symm ⟨γBaseJoin, hγBase_inr⟩
  let γBase : Edge ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap))
      ((simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv γBaseMap)) :=
    ⟨SSet.yonedaEquiv γBaseMap, rfl, rfl⟩
  have hr₀_γBaseSrc : r₀.app (op ⦋0⦌) ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap)) =
      overcategoryVertex (Edge.id x) := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const x)).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryVertexEquiv_overcategoryVertex]
    have hSrc : SSet.yonedaEquiv.symm ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap)) =
        stdSimplex.δ (1 : Fin 2) ≫ γBaseMap := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hSrc, simplicialOvercategoryHomEquiv_naturality]
    have hVal : (simplicialOvercategoryHomEquiv Hcoh₀ Δ[1] γBaseMap).val = γBaseJoin :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv Hcoh₀ Δ[1]).apply_symm_apply ⟨γBaseJoin, hγBase_inr⟩)
    rw [hVal, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    dsimp only [γBaseJoin]
    rw [← Category.assoc]
    have hL : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
          (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I)) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) γCoh =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const, Category.comp_id]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, hγ_0, SSet.comp_const]
    rw [hL, Category.assoc, h₀, const_zero_comp_edge, yonedaEquiv_symm_edge_id, SSet.comp_const]
  have hr₁_γBaseTgt : r₁.app (op ⦋0⦌) ((simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv γBaseMap)) =
      overcategoryVertex (Edge.id x') := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const x')).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryVertexEquiv_overcategoryVertex]
    have hTgt : SSet.yonedaEquiv.symm ((simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv γBaseMap)) =
        stdSimplex.δ (0 : Fin 2) ≫ γBaseMap := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hTgt, simplicialOvercategoryHomEquiv_naturality]
    have hVal : (simplicialOvercategoryHomEquiv Hcoh₀ Δ[1] γBaseMap).val = γBaseJoin :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv Hcoh₀ Δ[1]).apply_symm_apply ⟨γBaseJoin, hγBase_inr⟩)
    rw [hVal, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    dsimp only [γBaseJoin]
    rw [← Category.assoc]
    have hL : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
          (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I)) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) γCoh =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const, Category.comp_id]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, hγ_1, SSet.comp_const]
    rw [hL, Category.assoc, h₁, const_zero_comp_edge, yonedaEquiv_symm_edge_id, SSet.comp_const]
  -- `γBase` is an iso in `ho(C_{/Hcoh₀})` because both endpoints are final!
  have hFinSrc : IsFinal (simplicialOvercategory Hcoh₀)
      ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap)) := by
    have hH : SimplicialMap.IsHFinal (r₀.app (op ⦋0⦌)
        ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap))) := by
      rw [hr₀_γBaseSrc]; exact (SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_overcategoryVertex_id x)
    exact (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hr₀_eq _).1 hH)
  have hFinTgt : IsFinal (simplicialOvercategory Hcoh₀)
      ((simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv γBaseMap)) := by
    have hr₁_eq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r₁).2 hr₁_cat
    have hH : SimplicialMap.IsHFinal (r₁.app (op ⦋0⦌)
        ((simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv γBaseMap))) := by
      rw [hr₁_γBaseTgt]; exact (SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_overcategoryVertex_id x')
    exact (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hr₁_eq _).1 hH)
  let tSrc := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinSrc).isTerminal_homotopyCategory.some
  let tTgt := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinTgt).isTerminal_homotopyCategory.some
  have hγBase_eq : homMk γBase = (tSrc.uniqueUpToIso tTgt).hom := tTgt.hom_ext _ _
  let : IsIso (homMk γBase) := by rw [hγBase_eq]; infer_instance
  -- Canonical isomorphism `eBase : Φ(id_x) ≅ id_{x'}` in `ho(C_{/x'})`.
  let eBase : HomotopyCategory.mk (Φ.app (op ⦋0⦌) (overcategoryVertex (Edge.id x))) ≅
      HomotopyCategory.mk (overcategoryVertex (Edge.id x')) :=
    eqToIso (congrArg HomotopyCategory.mk (congrArg (Φ.app (op ⦋0⦌)) hr₀_γBaseSrc).symm) ≪≫
    (mapHomotopyCategory r₁).mapIso (ηR0.app (HomotopyCategory.mk _)) ≪≫
    (mapHomotopyCategory r₁).mapIso (asIso (homMk γBase)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk hr₁_γBaseTgt)
  -- For EVERY shape `π : K ⟶ Δ[1]`, `Q : EdgeLimitCone f π`, `Q' : EdgeLimitCone f' π`,
  -- lift `Q` to a final vertex `qL` in `C_{/Hcoh_π}` and get canonical iso `coneIso : Φ(Q.eval v₀) ≅ Q'.eval v₀`!
  have exists_coneLift : ∀ {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u}))
      (Q : EdgeLimitCone f π),
      ∃ qL : (simplicialOvercategory (HcohDiag π)) _⦋0⦌,
        (R₀ π).app (op ⦋0⦌) qL = coneSliceVertex Q.cone Q.base_eq ∧
        IsFinal (simplicialOvercategory (HcohDiag π)) qL := by
    intro K π Q
    let : (simplicialOvercategory (HcohDiag π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f π)).Quasicategory := quasicategory_simplicialOvercategory _
    have hSqL : CommSq (SSet.Subcomplex.isInitialBot.to (simplicialOvercategory (HcohDiag π)))
        (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (R₀ π)
        (SSet.const (coneSliceVertex Q.cone Q.base_eq)) :=
      ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    let : HasLiftingProperty (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (R₀ π) :=
      (trivialKanFibrations_eq_rlp_monomorphisms.le (R₀ π) (hR₀_triv π)) _ inferInstance
    let : hSqL.HasLift := HasLiftingProperty.sq_hasLift hSqL
    let qL := SSet.yonedaEquiv hSqL.lift
    have hqL : (R₀ π).app (op ⦋0⦌) qL = coneSliceVertex Q.cone Q.base_eq := by
      dsimp only [qL]; rw [← SSet.yonedaEquiv_comp, hSqL.fac_right, SSet.yonedaEquiv_const]
    have hR₀_eq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₀ π)).2
      (categoricalEquivalences_of_trivialKanFibrations (hR₀_triv π))
    have hFin : IsFinal (simplicialOvercategory (HcohDiag π)) qL :=
      (SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hR₀_eq qL).1
          (hqL.symm ▸ (SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_coneSliceVertex Q.isLimit Q.base_eq)))
    exact ⟨qL, hqL, hFin⟩
  -- For any shape `π`, given `Q : EdgeLimitCone f π`, `Q' : EdgeLimitCone f' π`, and `v₀`, construct
  -- the canonical iso `coneIso Q Q' v₀ hv₀ : Φ(Q.eval v₀) ≅ Q'.eval v₀`, natural in `φ` and preserving basepoints!
  let coneIso {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
      (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f' π)
      (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
      HomotopyCategory.mk (Φ.app (op ⦋0⦌) (Q.eval v₀ hv₀)) ≅
        HomotopyCategory.mk (Q'.eval v₀ hv₀) := by
    let : (simplicialOvercategory (HcohDiag π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f' π)).Quasicategory := quasicategory_simplicialOvercategory _
    let qL := (exists_coneLift π Q).choose
    have hqL0 : (R₀ π).app (op ⦋0⦌) qL = coneSliceVertex Q.cone Q.base_eq := (exists_coneLift π Q).choose_spec.1
    have hFin : IsFinal (simplicialOvercategory (HcohDiag π)) qL := (exists_coneLift π Q).choose_spec.2
    have hR₁_eq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π)).2
      (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π))
    have hFin1 : IsFinal (simplicialOvercategory (edgeDiagram f' π)) ((R₁ π).app (op ⦋0⦌) qL) :=
      (SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hR₁_eq qL).2
          ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin))
    let t1 := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin1).isTerminal_homotopyCategory.some
    let tQ' := (isTerminal_coneSliceVertex Q'.base_eq Q'.isLimit).some
    have hEq0 : Φ.app (op ⦋0⦌) (Q.eval v₀ hv₀) =
        r₁.app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (r₀.app (op ⦋0⦌) ((evH π v₀ hv₀).app (op ⦋0⦌) qL))) := by
      change r₁.app (op ⦋0⦌) (s₀.app (op ⦋0⦌)
        ((simplicialOvercategoryRestrict (SSet.const v₀) (const_edgeDiagram_eq f v₀ hv₀)).app
          (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq))) = _
      rw [← hqL0]
      exact congrArg (r₁.app (op ⦋0⦌) ∘ s₀.app (op ⦋0⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hEv0 π v₀ hv₀) (op ⦋0⦌)) qL).symm
    have hEq1 : r₁.app (op ⦋0⦌) ((evH π v₀ hv₀).app (op ⦋0⦌) qL) =
        (simplicialOvercategoryRestrict (SSet.const v₀) (const_edgeDiagram_eq f' v₀ hv₀)).app
          (op ⦋0⦌) ((R₁ π).app (op ⦋0⦌) qL) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hEv1 π v₀ hv₀) (op ⦋0⦌)) qL
    exact eqToIso (congrArg HomotopyCategory.mk hEq0) ≪≫
      (mapHomotopyCategory r₁).mapIso (ηR0.app (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL))) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hEq1) ≪≫
      (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v₀)
        (const_edgeDiagram_eq f' v₀ hv₀))).mapIso (t1.uniqueUpToIso tQ')
  have hConeEq : ∀ {K₀ : SSet.{u}} {π₀ : K₀ ⟶ (Δ[1] : SSet.{u})}
      (Qa : EdgeLimitCone f π₀) (Qb : EdgeLimitCone f' π₀)
      (v : K₀ _⦋0⦌) (hv : π₀.app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 0)
      (hL0 : (mapHomotopyCategory Φ).obj (HomotopyCategory.mk (Qa.eval v hv)) =
        (mapHomotopyCategory r₁).obj ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀).obj
          (HomotopyCategory.mk ((evH π₀ v hv).app (op ⦋0⦌) (exists_coneLift π₀ Qa).choose))))
      (hR0 : (mapHomotopyCategory r₁).obj ((𝟭 _).obj
          (HomotopyCategory.mk ((evH π₀ v hv).app (op ⦋0⦌) (exists_coneLift π₀ Qa).choose))) =
        HomotopyCategory.mk ((simplicialOvercategoryRestrict (SSet.const v)
          (const_edgeDiagram_eq f' v hv)).app (op ⦋0⦌)
          ((R₁ π₀).app (op ⦋0⦌) (exists_coneLift π₀ Qa).choose)))
      (t1 : letI : (simplicialOvercategory (edgeDiagram f' π₀)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        IsTerminal (HomotopyCategory.mk ((R₁ π₀).app (op ⦋0⦌) (exists_coneLift π₀ Qa).choose)))
      (tQ' : letI : (simplicialOvercategory (edgeDiagram f' π₀)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        IsTerminal (HomotopyCategory.mk (coneSliceVertex Qb.cone Qb.base_eq))),
      (coneIso Qa Qb v hv).hom =
        eqToHom hL0 ≫
        (mapHomotopyCategory r₁).map (ηR0.hom.app
          (HomotopyCategory.mk ((evH π₀ v hv).app (op ⦋0⦌) (exists_coneLift π₀ Qa).choose))) ≫
        eqToHom hR0 ≫
        (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v)
          (const_edgeDiagram_eq f' v hv))).map (t1.uniqueUpToIso tQ').hom := by
    intro K₀ π₀ Qa Qb v hv hL0 hR0 t1 tQ'
    let : (simplicialOvercategory (edgeDiagram f' π₀)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    dsimp only [coneIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    refine congrArg (fun (m : HomotopyCategory.mk ((R₁ π₀).app (op ⦋0⦌) (exists_coneLift π₀ Qa).choose) ⟶
        HomotopyCategory.mk (coneSliceVertex Qb.cone Qb.base_eq)) ↦
      eqToHom hL0 ≫ (mapHomotopyCategory r₁).map (ηR0.hom.app _) ≫
      eqToHom hR0 ≫ (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v)
        (const_edgeDiagram_eq f' v hv))).map m) ?_
    exact tQ'.hom_ext _ _
  -- Naturality of `coneIso` under any shape map `φ : K' ⟶ K` over `Δ[1]` with `φ(v₀') = v₀`.
  have coneIso_res : ∀ {K K' : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})} {π' : K' ⟶ (Δ[1] : SSet.{u})}
      (Q : EdgeLimitCone f π) (Q₁ : EdgeLimitCone f π')
      (Q' : EdgeLimitCone f' π) (Q₁' : EdgeLimitCone f' π')
      (φ : K' ⟶ K) (hφ : φ ≫ π = π')
      (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
      (v₀' : K' _⦋0⦌) (hv₀' : π'.app (op ⦋0⦌) v₀' = stdSimplex.obj₀Equiv.symm 0)
      (hφv : φ.app (op ⦋0⦌) v₀' = v₀),
      (mapHomotopyCategory Φ).map (Q.res Q₁ φ hφ v₀ hv₀ v₀' hv₀' hφv) ≫
        (coneIso Q₁ Q₁' v₀' hv₀').hom =
      (coneIso Q Q' v₀ hv₀).hom ≫ Q'.res Q₁' φ hφ v₀ hv₀ v₀' hv₀' hφv := by
    intro K K' π π' Q Q₁ Q' Q₁' φ hφ v₀ hv₀ v₀' hv₀' hφv
    let : (simplicialOvercategory (HcohDiag π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (HcohDiag π')).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f π')).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f' π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f' π')).Quasicategory := quasicategory_simplicialOvercategory _
    let qL := (exists_coneLift π Q).choose
    let qL₁ := (exists_coneLift π' Q₁).choose
    have hqL0 := (exists_coneLift π Q).choose_spec.1
    have hqL₁0 := (exists_coneLift π' Q₁).choose_spec.1
    have hFin₁ := (exists_coneLift π' Q₁).choose_spec.2
    let φH : simplicialOvercategory (HcohDiag π) ⟶ simplicialOvercategory (HcohDiag π') :=
      simplicialOvercategoryRestrict (φ ▷ I) (by
        dsimp only [HcohDiag]; rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hφ])
    let φ0 : simplicialOvercategory (edgeDiagram f π) ⟶ simplicialOvercategory (edgeDiagram f π') :=
      simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)
    let φ1 : simplicialOvercategory (edgeDiagram f' π) ⟶ simplicialOvercategory (edgeDiagram f' π') :=
      simplicialOvercategoryRestrict φ (edgeDiagram_precomp f' φ hφ)
    have hφR0 : φH ≫ R₀ π' = R₀ π ≫ φ0 := by
      dsimp only [φH, R₀, φ0]
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      apply simplicialOvercategoryRestrict_congr
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hφR1 : φH ≫ R₁ π' = R₁ π ≫ φ1 := by
      dsimp only [φH, R₁, φ1]
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      apply simplicialOvercategoryRestrict_congr
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hφEvH : φH ≫ evH π' v₀' hv₀' = evH π v₀ hv₀ := by
      dsimp only [φH, evH]
      rw [simplicialOvercategoryRestrict_comp_eq]
      apply simplicialOvercategoryRestrict_congr
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp, hφv]
    let tqL₁ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin₁).isTerminal_homotopyCategory.some
    let uH : HomotopyCategory.mk (φH.app (op ⦋0⦌) qL) ⟶ HomotopyCategory.mk qL₁ :=
      tqL₁.from (HomotopyCategory.mk (φH.app (op ⦋0⦌) qL))
    -- `R₀ π'` sends `uH` to `tQ₁.from (φ0 (Q))`, and `R₁ π'` sends `uH` to `t1(π) ≫ φ1 ⟶ tQ₁'`.
    let tQ₁ := (isTerminal_coneSliceVertex Q₁.base_eq Q₁.isLimit).some
    let tQ₁' := (isTerminal_coneSliceVertex Q₁'.base_eq Q₁'.isLimit).some
    have hU0 : (mapHomotopyCategory (R₀ π')).map uH =
        eqToHom (congrArg HomotopyCategory.mk
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hφR0 (op ⦋0⦌)) qL).trans
            (congrArg (φ0.app (op ⦋0⦌)) hqL0))) ≫
        tQ₁.from (HomotopyCategory.mk (φ0.app (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq))) ≫
        eqToHom (congrArg HomotopyCategory.mk hqL₁0.symm) := by
      have h1 := tQ₁.hom_ext
        (eqToHom (congrArg HomotopyCategory.mk
            ((ConcreteCategory.congr_hom (NatTrans.congr_app hφR0 (op ⦋0⦌)) qL).trans
              (congrArg (φ0.app (op ⦋0⦌)) hqL0)).symm) ≫
          (mapHomotopyCategory (R₀ π')).map uH ≫
          eqToHom (congrArg HomotopyCategory.mk hqL₁0))
        (tQ₁.from (HomotopyCategory.mk (φ0.app (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq))))
      rw [← Category.assoc] at h1
      have h2 := congrArg (fun z ↦ eqToHom (congrArg HomotopyCategory.mk
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hφR0 (op ⦋0⦌)) qL).trans
            (congrArg (φ0.app (op ⦋0⦌)) hqL0))) ≫ z ≫
        eqToHom (congrArg HomotopyCategory.mk hqL₁0.symm)) h1
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id, Category.id_comp] using h2
    -- Apply `evH π' v₀' hv₀'` to `uH` in `ho(C_{/Hcoh₀})`: naturality of `ηR0` connects the two sides!
    let mH : HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL) ⟶
        HomotopyCategory.mk ((evH π' v₀' hv₀').app (op ⦋0⦌) qL₁) :=
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hφEvH (op ⦋0⦌)) qL).symm) ≫
      (mapHomotopyCategory (evH π' v₀' hv₀')).map uH
    have hNat := ηR0.hom.naturality mH
    have hNatR₁ := congrArg (mapHomotopyCategory r₁).map hNat
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hNatR₁
    -- Compare `(mapHomotopyCategory (r₀ ≫ Φ)) mH` with `(mapHomotopyCategory Φ) (Q.res Q₁ φ)`.
    let ev0' := simplicialOvercategoryRestrict (SSet.const v₀') (const_edgeDiagram_eq f v₀' hv₀')
    let ev1' := simplicialOvercategoryRestrict (SSet.const v₀') (const_edgeDiagram_eq f' v₀' hv₀')
    have hLHS_mH : (mapHomotopyCategory r₁).map ((mapHomotopyCategory s₀).map
        ((mapHomotopyCategory r₀).map mH)) =
        eqToHom (congrArg HomotopyCategory.mk (by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hEv0 π v₀ hv₀) (op ⦋0⦌)) qL
          exact congrArg (r₁.app (op ⦋0⦌) ∘ s₀.app (op ⦋0⦌)) (h1.trans (congrArg _ hqL0)))) ≫
        (mapHomotopyCategory Φ).map (Q.res Q₁ φ hφ v₀ hv₀ v₀' hv₀' hφv) ≫
        eqToHom (congrArg HomotopyCategory.mk (by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hEv0 π' v₀' hv₀') (op ⦋0⦌)) qL₁
          have h2 : (ev0'.app (op ⦋0⦌)) ((R₀ π').app (op ⦋0⦌) qL₁) =
              ev0'.app (op ⦋0⦌) (coneSliceVertex Q₁.cone Q₁.base_eq) :=
            congrArg (ev0'.app (op ⦋0⦌)) hqL₁0
          exact congrArg (r₁.app (op ⦋0⦌) ∘ s₀.app (op ⦋0⦌)) (h1.trans h2).symm)) := by
      have hC1 : mapHomotopyCategory (evH π' v₀' hv₀') ⋙ mapHomotopyCategory r₀ =
          mapHomotopyCategory (R₀ π') ⋙ mapHomotopyCategory ev0' := by
        rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hEv0 π' v₀' hv₀']
      have hR0_mH := Functor.congr_hom hC1 uH
      have hEv0_uH := congrArg (mapHomotopyCategory ev0').map hU0
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hEv0_uH
      dsimp only [mH]
      rw [(mapHomotopyCategory r₀).map_comp, eqToHom_map]
      change (mapHomotopyCategory r₁).map ((mapHomotopyCategory s₀).map
        (eqToHom _ ≫ (mapHomotopyCategory (evH π' v₀' hv₀') ⋙ mapHomotopyCategory r₀).map uH)) = _
      rw [hR0_mH]
      dsimp only [Functor.comp_map]
      rw [hEv0_uH]
      have hΦeq : mapHomotopyCategory s₀ ⋙ mapHomotopyCategory r₁ = mapHomotopyCategory Φ :=
        (mapHomotopyCategory_comp_eq s₀ r₁).symm
      have hStep2 : ∀ {a b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
          (g : a ⟶ b), (mapHomotopyCategory r₁).map ((mapHomotopyCategory s₀).map g) =
          (mapHomotopyCategory Φ).map g := fun g ↦ by
        simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
          Functor.congr_hom hΦeq g
      rw [hStep2]
      dsimp only [EdgeLimitCone.res, edgeConeResMap]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rfl
    have hRHS_mH : (mapHomotopyCategory r₁).map mH ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (hEv1 π' v₀' hv₀') (op ⦋0⦌)) qL₁ :
            r₁.app (op ⦋0⦌) ((evH π' v₀' hv₀').app (op ⦋0⦌) qL₁) =
            ev1'.app (op ⦋0⦌) ((R₁ π').app (op ⦋0⦌) qL₁))) ≫
        (mapHomotopyCategory ev1').map
          ((((SimplicialMap.isHFinal_iff_isFinal _).2
            ((SimplicialMap.isHFinal_iff_isFinal _).1
              ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
                ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π')).2
                  (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π'))) qL₁).2
                ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin₁)))).isTerminal_homotopyCategory.some).uniqueUpToIso tQ₁').hom =
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (hEv1 π v₀ hv₀) (op ⦋0⦌)) qL :
            r₁.app (op ⦋0⦌) ((evH π v₀ hv₀).app (op ⦋0⦌) qL) =
            (simplicialOvercategoryRestrict (SSet.const v₀) (const_edgeDiagram_eq f' v₀ hv₀)).app
              (op ⦋0⦌) ((R₁ π).app (op ⦋0⦌) qL))) ≫
        (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v₀)
          (const_edgeDiagram_eq f' v₀ hv₀))).map
          ((((SimplicialMap.isHFinal_iff_isFinal _).2
            ((SimplicialMap.isHFinal_iff_isFinal _).1
              ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
                ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π)).2
                  (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π))) qL).2
                ((SimplicialMap.isHFinal_iff_isFinal _).2 (exists_coneLift π Q).choose_spec.2)))).isTerminal_homotopyCategory.some).uniqueUpToIso
            (isTerminal_coneSliceVertex Q'.base_eq Q'.isLimit).some).hom ≫
        Q'.res Q₁' φ hφ v₀ hv₀ v₀' hv₀' hφv := by
      have hC1 : mapHomotopyCategory (evH π' v₀' hv₀') ⋙ mapHomotopyCategory r₁ =
          mapHomotopyCategory (R₁ π') ⋙ mapHomotopyCategory ev1' := by
        rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hEv1 π' v₀' hv₀']
      have hR1_mH := Functor.congr_hom hC1 uH
      have hEv1_φ : φ1 ≫ ev1' = simplicialOvercategoryRestrict (SSet.const v₀)
          (const_edgeDiagram_eq f' v₀ hv₀) := by
        dsimp only [φ1, ev1']
        rw [simplicialOvercategoryRestrict_comp_eq]
        exact simplicialOvercategoryRestrict_congr (by rw [SSet.const_comp, hφv]) _ _
      have hC2 : mapHomotopyCategory φ1 ⋙ mapHomotopyCategory ev1' =
          mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v₀)
            (const_edgeDiagram_eq f' v₀ hv₀)) := by
        rw [← mapHomotopyCategory_comp_eq, hEv1_φ]
      let isoA := (((SimplicialMap.isHFinal_iff_isFinal _).2
        ((SimplicialMap.isHFinal_iff_isFinal _).1
          ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π)).2
              (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π))) qL).2
            ((SimplicialMap.isHFinal_iff_isFinal _).2 (exists_coneLift π Q).choose_spec.2)))).isTerminal_homotopyCategory.some).uniqueUpToIso
        (isTerminal_coneSliceVertex Q'.base_eq Q'.isLimit).some
      let isoB := (((SimplicialMap.isHFinal_iff_isFinal _).2
        ((SimplicialMap.isHFinal_iff_isFinal _).1
          ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π')).2
              (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π'))) qL₁).2
            ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin₁)))).isTerminal_homotopyCategory.some).uniqueUpToIso tQ₁'
      have hSq1 : (mapHomotopyCategory (R₁ π')).map uH ≫ isoB.hom =
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app hφR1 (op ⦋0⦌)) qL)) ≫
          (mapHomotopyCategory φ1).map isoA.hom ≫
          tQ₁'.from (HomotopyCategory.mk (φ1.app (op ⦋0⦌) (coneSliceVertex Q'.cone Q'.base_eq))) :=
        tQ₁'.hom_ext _ _
      have hEvSq1 := congrArg (mapHomotopyCategory ev1').map hSq1
      simp only [Functor.map_comp, eqToHom_map] at hEvSq1
      have hNat2 := Functor.congr_hom hC2 isoA.hom
      dsimp only [mH]
      rw [(mapHomotopyCategory r₁).map_comp, eqToHom_map]
      change (eqToHom _ ≫ (mapHomotopyCategory (evH π' v₀' hv₀') ⋙ mapHomotopyCategory r₁).map uH) ≫
        eqToHom _ ≫ (mapHomotopyCategory ev1').map isoB.hom = _
      rw [hR1_mH]
      dsimp only [Functor.comp_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← (mapHomotopyCategory ev1').map_comp, hSq1]
      simp only [Functor.map_comp, eqToHom_map]
      have hNat2' : (mapHomotopyCategory ev1').map ((mapHomotopyCategory φ1).map isoA.hom) =
          eqToHom _ ≫ (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v₀)
            (const_edgeDiagram_eq f' v₀ hv₀))).map isoA.hom ≫ eqToHom _ := hNat2
      rw [hNat2']
      simp only [Category.assoc, eqToHom_trans_assoc]
      rfl
    -- Assemble from `hNatR₁`, `hLHS_mH`, and `hRHS_mH`!
    have hEqL : (mapHomotopyCategory Φ).obj (HomotopyCategory.mk (Q.eval v₀ hv₀)) =
        (mapHomotopyCategory r₁).obj
          ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀).obj
            (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL))) :=
      congrArg HomotopyCategory.mk (by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hEv0 π v₀ hv₀) (op ⦋0⦌)) qL
        have h2 := congrArg ((simplicialOvercategoryRestrict (SSet.const v₀)
          (const_edgeDiagram_eq f v₀ hv₀)).app (op ⦋0⦌)) hqL0
        exact (congrArg (r₁.app (op ⦋0⦌) ∘ s₀.app (op ⦋0⦌)) (h1.trans h2)).symm)
    have hEqR : (mapHomotopyCategory r₁).obj
          ((𝟭 _).obj (HomotopyCategory.mk ((evH π' v₀' hv₀').app (op ⦋0⦌) qL₁))) =
        HomotopyCategory.mk (ev1'.app (op ⦋0⦌) ((R₁ π').app (op ⦋0⦌) qL₁)) :=
      congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hEv1 π' v₀' hv₀') (op ⦋0⦌)) qL₁ :
          r₁.app (op ⦋0⦌) ((evH π' v₀' hv₀').app (op ⦋0⦌) qL₁) =
          ev1'.app (op ⦋0⦌) ((R₁ π').app (op ⦋0⦌) qL₁))
    have hA := congrArg (fun z ↦ eqToHom hEqL ≫ z ≫ eqToHom hEqR ≫
      (mapHomotopyCategory ev1').map
        ((((SimplicialMap.isHFinal_iff_isFinal _).2
          ((SimplicialMap.isHFinal_iff_isFinal _).1
            ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
              ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π')).2
                (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π'))) qL₁).2
              ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin₁)))).isTerminal_homotopyCategory.some).uniqueUpToIso tQ₁').hom) hNatR₁
    rw [hLHS_mH] at hA
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hA
    rw [hRHS_mH] at hA
    have hEqL' : (mapHomotopyCategory Φ).obj (HomotopyCategory.mk (Q₁.eval v₀' hv₀')) =
        (mapHomotopyCategory r₁).obj
          ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀).obj
            (HomotopyCategory.mk ((evH π' v₀' hv₀').app (op ⦋0⦌) qL₁))) :=
      congrArg HomotopyCategory.mk (by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hEv0 π' v₀' hv₀') (op ⦋0⦌)) qL₁
        have h2 := congrArg ((simplicialOvercategoryRestrict (SSet.const v₀')
          (const_edgeDiagram_eq f v₀' hv₀')).app (op ⦋0⦌)) hqL₁0
        exact (congrArg (r₁.app (op ⦋0⦌) ∘ s₀.app (op ⦋0⦌)) (h1.trans h2)).symm)
    have hEqR0 : (mapHomotopyCategory r₁).obj
          ((𝟭 _).obj (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL))) =
        HomotopyCategory.mk ((simplicialOvercategoryRestrict (SSet.const v₀)
          (const_edgeDiagram_eq f' v₀ hv₀)).app (op ⦋0⦌) ((R₁ π).app (op ⦋0⦌) qL)) :=
      congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hEv1 π v₀ hv₀) (op ⦋0⦌)) qL :
          r₁.app (op ⦋0⦌) ((evH π v₀ hv₀).app (op ⦋0⦌) qL) =
          (simplicialOvercategoryRestrict (SSet.const v₀)
            (const_edgeDiagram_eq f' v₀ hv₀)).app (op ⦋0⦌) ((R₁ π).app (op ⦋0⦌) qL))
    let tA1 := (((SimplicialMap.isHFinal_iff_isFinal _).2
      ((SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π)).2
            (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π))) qL).2
          ((SimplicialMap.isHFinal_iff_isFinal _).2 (exists_coneLift π Q).choose_spec.2)))).isTerminal_homotopyCategory.some)
    let tB1 := (((SimplicialMap.isHFinal_iff_isFinal _).2
      ((SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π')).2
            (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π'))) qL₁).2
          ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin₁)))).isTerminal_homotopyCategory.some)
    rw [hConeEq Q₁ Q₁' v₀' hv₀' hEqL' hEqR tB1 tQ₁',
        hConeEq Q Q' v₀ hv₀ hEqL hEqR0 tA1 (isTerminal_coneSliceVertex Q'.base_eq Q'.isLimit).some]
    simpa only [Category.assoc] using hA
  -- Basepoint compatibility of `coneIso`: `Φ(Q.basePointHom) ≫ (coneIso Q Q').hom = eBase.hom ≫ Q'.basePointHom`.
  have coneIso_basePoint : ∀ {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
      (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f' π)
      (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0),
      (mapHomotopyCategory Φ).map (Q.basePointHom v₀ hv₀) ≫ (coneIso Q Q' v₀ hv₀).hom =
        eBase.hom ≫ Q'.basePointHom v₀ hv₀ := by
    intro K π Q Q' v₀ hv₀
    let : (simplicialOvercategory (HcohDiag π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f π)).Quasicategory := quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeDiagram f' π)).Quasicategory := quasicategory_simplicialOvercategory _
    -- Build the constant edge `γ_π : c0_π ⟶ c1_π` in `C_{/Hcoh_π}` restricting to `constEdgeCone f π`,
    -- `constEdgeCone f' π`, and `γBase` under `R₀`, `R₁`, `evH`!
    let γJoin : simplicialJoin (Δ[1] : SSet.{u}) (K ⊗ I) ⟶ C :=
      lift (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (fst K I ≫ π)) ≫ collapseEdgeConeMap)
        (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ snd K I) ≫ γCoh) ≫ Hcoh
    have hγ_inr' : simplicialJoinInr (Δ[1] : SSet.{u}) (K ⊗ I) ≫ γJoin = HcohDiag π := by
      dsimp only [γJoin, HcohDiag]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, whiskerRight_fst,
          ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, inr_collapseEdgeConeMap,
          Category.comp_id]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, whiskerRight_snd,
          ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hγ_inr, Category.comp_id]
    let γMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (HcohDiag π) :=
      (simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1]).symm ⟨γJoin, hγ_inr'⟩
    let γEdge : Edge ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap))
        ((simplicialOvercategory (HcohDiag π)).δ 0 (SSet.yonedaEquiv γMap)) :=
      ⟨SSet.yonedaEquiv γMap, rfl, rfl⟩
    have hγEv : γMap ≫ evH π v₀ hv₀ = γBaseMap := by
      apply (simplicialOvercategoryHomEquiv Hcoh₀ Δ[1]).injective; apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict]
      have hV1 : (simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1] γMap).val = γJoin :=
        congrArg Subtype.val ((simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1]).apply_symm_apply _)
      have hV2 : (simplicialOvercategoryHomEquiv Hcoh₀ Δ[1] γBaseMap).val = γBaseJoin :=
        congrArg Subtype.val ((simplicialOvercategoryHomEquiv Hcoh₀ Δ[1]).apply_symm_apply _)
      rw [hV1, hV2]
      dsimp only [γJoin, γBaseJoin]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, ← Category.assoc, ← Functor.map_comp]
        change simplicialJoinBifunctor.map ((𝟙 (Δ[1] : SSet.{u}) ≫ 𝟙 Δ[1]) ×ₘ
            (lift (SSet.const v₀) (𝟙 I) ≫ fst K I ≫ π)) ≫ collapseEdgeConeMap = _
        rw [Category.id_comp, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, hv₀]
        have hFst : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : I ⟶ Δ[1])) =
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from I) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
          rw [← Functor.map_comp]
          change _ = simplicialJoinBifunctor.map ((𝟙 Δ[1] ≫ 𝟙 Δ[1]) ×ₘ
            (stdSimplex.isTerminalObj₀.from I ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
          rw [Category.id_comp, SSet.comp_const]
        rw [hFst, Category.assoc, leg_zero_collapseEdgeConeMap, SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, ← Category.assoc, ← Functor.map_comp]
        change simplicialJoinBifunctor.map ((𝟙 (Δ[1] : SSet.{u}) ≫ 𝟙 Δ[1]) ×ₘ
            (lift (SSet.const v₀) (𝟙 I) ≫ snd K I)) ≫ γCoh = _
        rw [Category.id_comp, CartesianMonoidalCategory.lift_snd,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hγR0 : (R₀ π).app (op ⦋0⦌) ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap)) =
        coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π) := by
      apply (simplicialOvercategoryVertexEquiv (edgeDiagram f π)).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict]
      have hSrc : SSet.yonedaEquiv.symm ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap)) =
          stdSimplex.δ (1 : Fin 2) ≫ γMap := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
      rw [hSrc, simplicialOvercategoryHomEquiv_naturality]
      have hV1 : (simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1] γMap).val = γJoin :=
        congrArg Subtype.val ((simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1]).apply_symm_apply _)
      have hV2 : (simplicialOvercategoryVertexEquiv (edgeDiagram f π)
          (coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π))).val = constEdgeCone f π :=
        congrArg Subtype.val ((simplicialOvercategoryVertexEquiv _).apply_symm_apply _)
      rw [hV1, hV2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      dsimp only [γJoin, constEdgeCone]
      rw [← Category.assoc, ← h₀, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, Category.comp_id, ← Category.assoc,
          ← Functor.map_comp]
        change simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1]) ×ₘ
            (lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ fst K I ≫ π)) ≫ collapseEdgeConeMap = _
        rw [Category.comp_id, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ π) =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ π) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
          rw [← Functor.map_comp]
          change _ = simplicialJoinBifunctor.map ((𝟙 Δ[0] ≫ stdSimplex.δ (1 : Fin 2)) ×ₘ (π ≫ 𝟙 Δ[1]))
          rw [Category.id_comp, Category.comp_id]
        rw [hSplit, Category.assoc, δ_collapseEdgeConeMap]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, SSet.comp_const, ← Category.assoc,
          ← Functor.map_comp]
        change simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1]) ×ₘ
            (lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ snd K I)) ≫ γCoh = _
        rw [Category.comp_id, CartesianMonoidalCategory.lift_snd]
        have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
              (SSet.const SSet.coherentIso.x₀ : K ⟶ I)) =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from K) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
              (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ I)) := by
          rw [← Functor.map_comp]
          change _ = simplicialJoinBifunctor.map ((𝟙 Δ[0] ≫ stdSimplex.δ (1 : Fin 2)) ×ₘ
            (stdSimplex.isTerminalObj₀.from K ≫ SSet.const SSet.coherentIso.x₀))
          rw [Category.id_comp, SSet.comp_const]
        rw [hSplit, Category.assoc, hγ_0, SSet.comp_const]
    have hγR1 : (R₁ π).app (op ⦋0⦌) ((simplicialOvercategory (HcohDiag π)).δ 0 (SSet.yonedaEquiv γMap)) =
        coneSliceVertex (constEdgeCone f' π) (inr_constEdgeCone f' π) := by
      apply (simplicialOvercategoryVertexEquiv (edgeDiagram f' π)).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict]
      have hTgt : SSet.yonedaEquiv.symm ((simplicialOvercategory (HcohDiag π)).δ 0 (SSet.yonedaEquiv γMap)) =
          stdSimplex.δ (0 : Fin 2) ≫ γMap := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
      rw [hTgt, simplicialOvercategoryHomEquiv_naturality]
      have hV1 : (simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1] γMap).val = γJoin :=
        congrArg Subtype.val ((simplicialOvercategoryHomEquiv (HcohDiag π) Δ[1]).apply_symm_apply _)
      have hV2 : (simplicialOvercategoryVertexEquiv (edgeDiagram f' π)
          (coneSliceVertex (constEdgeCone f' π) (inr_constEdgeCone f' π))).val = constEdgeCone f' π :=
        congrArg Subtype.val ((simplicialOvercategoryVertexEquiv _).apply_symm_apply _)
      rw [hV1, hV2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      dsimp only [γJoin, constEdgeCone]
      rw [← Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, Category.comp_id, ← Category.assoc,
          ← Functor.map_comp]
        change simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1]) ×ₘ
            (lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ fst K I ≫ π)) ≫ collapseEdgeConeMap = _
        rw [Category.comp_id, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ π) =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ π) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
          rw [← Functor.map_comp]
          change _ = simplicialJoinBifunctor.map ((𝟙 Δ[0] ≫ stdSimplex.δ (0 : Fin 2)) ×ₘ (π ≫ 𝟙 Δ[1]))
          rw [Category.id_comp, Category.comp_id]
        rw [hSplit, Category.assoc, δ_collapseEdgeConeMap]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd, SSet.comp_const, ← Category.assoc,
          ← Functor.map_comp]
        change simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ 𝟙 Δ[1]) ×ₘ
            (lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ snd K I)) ≫ γCoh = _
        rw [Category.comp_id, CartesianMonoidalCategory.lift_snd]
        have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
              (SSet.const SSet.coherentIso.x₁ : K ⟶ I)) =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from K) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
              (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ I)) := by
          rw [← Functor.map_comp]
          change _ = simplicialJoinBifunctor.map ((𝟙 Δ[0] ≫ stdSimplex.δ (0 : Fin 2)) ×ₘ
            (stdSimplex.isTerminalObj₀.from K ≫ SSet.const SSet.coherentIso.x₁))
          rw [Category.id_comp, SSet.comp_const]
        rw [hSplit, Category.assoc, hγ_1, SSet.comp_const]
    -- Now use finality of `qL` in `C_{/Hcoh_π}`: `γEdge ≫ tqL.from c1 = tqL.from c0`!
    let qL := (exists_coneLift π Q).choose
    have hqL0 := (exists_coneLift π Q).choose_spec.1
    have hFin := (exists_coneLift π Q).choose_spec.2
    let tqL := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin).isTerminal_homotopyCategory.some
    let u0 := tqL.from (HomotopyCategory.mk ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap)))
    let u1 := tqL.from (HomotopyCategory.mk ((simplicialOvercategory (HcohDiag π)).δ 0 (SSet.yonedaEquiv γMap)))
    have hTri : homMk γEdge ≫ u1 = u0 := tqL.hom_ext _ _
    have hEvTri := congrArg (mapHomotopyCategory (evH π v₀ hv₀)).map hTri
    rw [Functor.map_comp] at hEvTri
    have hEqSrc : (evH π v₀ hv₀).app (op ⦋0⦌)
        ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap)) =
        (simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap) := by
      have h1 := congrArg (fun g ↦ (simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv g)) hγEv
      have h2 : (simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv (γMap ≫ evH π v₀ hv₀)) =
          (evH π v₀ hv₀).app (op ⦋0⦌) ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap)) := by
        rw [SSet.yonedaEquiv_comp, ← SSet.δ_naturality_apply]
      exact h2.symm.trans h1
    have hEqTgt : (simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv γBaseMap) =
        (evH π v₀ hv₀).app (op ⦋0⦌)
          ((simplicialOvercategory (HcohDiag π)).δ 0 (SSet.yonedaEquiv γMap)) := by
      have h1 := congrArg (fun g ↦ (simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv g)) hγEv
      have h2 : (simplicialOvercategory Hcoh₀).δ 0 (SSet.yonedaEquiv (γMap ≫ evH π v₀ hv₀)) =
          (evH π v₀ hv₀).app (op ⦋0⦌) ((simplicialOvercategory (HcohDiag π)).δ 0 (SSet.yonedaEquiv γMap)) := by
        rw [SSet.yonedaEquiv_comp, ← SSet.δ_naturality_apply]
      exact h1.symm.trans h2
    have hEvγ : (mapHomotopyCategory (evH π v₀ hv₀)).map (homMk γEdge) =
        eqToHom (congrArg HomotopyCategory.mk hEqSrc) ≫
        homMk γBase ≫
        eqToHom (congrArg HomotopyCategory.mk hEqTgt) := by
      rw [mapHomotopyCategory_map_homMk]
      have key : ∀ {a b c d : (simplicialOvercategory Hcoh₀) _⦋0⦌} (hab : a = b) (hcd : c = d)
          (p : Edge a d) (q : Edge b c), p.edge = q.edge →
          homMk p = eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk q ≫
            eqToHom (congrArg HomotopyCategory.mk hcd) := by
        rintro a _ c _ rfl rfl p q hp; simp [Edge.ext hp]
      exact key hEqSrc hEqTgt (γEdge.map (evH π v₀ hv₀)) γBase (by
        change (evH π v₀ hv₀).app (op ⦋1⦌) (SSet.yonedaEquiv γMap) = SSet.yonedaEquiv γBaseMap
        rw [← SSet.yonedaEquiv_comp, hγEv])
    -- Naturality of `ηR0` on `(mapHomotopyCategory (evH π v₀ hv₀)).map u0`!
    let m0 : HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌)
          ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap))) ⟶
        HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL) :=
      (mapHomotopyCategory (evH π v₀ hv₀)).map u0
    have hNat0 := congrArg (mapHomotopyCategory r₁).map (ηR0.hom.naturality m0)
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hNat0
    -- Identify `Φ(Q.basePointHom)` with `r₁(s₀(r₀(m0)))` and `Q'.basePointHom` with `r₁(evH(u1))`.
    let ev0 := simplicialOvercategoryRestrict (SSet.const v₀) (const_edgeDiagram_eq f v₀ hv₀)
    let ev1 := simplicialOvercategoryRestrict (SSet.const v₀) (const_edgeDiagram_eq f' v₀ hv₀)
    let tQ := (isTerminal_coneSliceVertex Q.base_eq Q.isLimit).some
    let tQ' := (isTerminal_coneSliceVertex Q'.base_eq Q'.isLimit).some
    have hR0_u0 : (mapHomotopyCategory (R₀ π)).map u0 =
        eqToHom (congrArg HomotopyCategory.mk hγR0) ≫
        tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π))) ≫
        eqToHom (congrArg HomotopyCategory.mk hqL0.symm) := by
      have h1 := tQ.hom_ext
        (eqToHom (congrArg HomotopyCategory.mk hγR0.symm) ≫
          (mapHomotopyCategory (R₀ π)).map u0 ≫ eqToHom (congrArg HomotopyCategory.mk hqL0))
        (tQ.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π))))
      rw [← Category.assoc] at h1
      have h2 := congrArg (fun z ↦ eqToHom (congrArg HomotopyCategory.mk hγR0) ≫ z ≫
        eqToHom (congrArg HomotopyCategory.mk hqL0.symm)) h1
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id, Category.id_comp] using h2
    let t1_bp := (((SimplicialMap.isHFinal_iff_isFinal _).2
      ((SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences (R₁ π)).2
            (categoricalEquivalences_of_trivialKanFibrations (hR₁_triv π))) qL).2
          ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin)))).isTerminal_homotopyCategory.some)
    let iso1 := t1_bp.uniqueUpToIso tQ'
    have hR1_u1 : (mapHomotopyCategory (R₁ π)).map u1 ≫ iso1.hom =
        eqToHom (congrArg HomotopyCategory.mk hγR1) ≫
        tQ'.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f' π) (inr_constEdgeCone f' π))) :=
      tQ'.hom_ext _ _
    have hC0 : mapHomotopyCategory (evH π v₀ hv₀) ⋙ mapHomotopyCategory r₀ =
        mapHomotopyCategory (R₀ π) ⋙ mapHomotopyCategory ev0 := by
      rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hEv0 π v₀ hv₀]
    have hC1 : mapHomotopyCategory (evH π v₀ hv₀) ⋙ mapHomotopyCategory r₁ =
        mapHomotopyCategory (R₁ π) ⋙ mapHomotopyCategory ev1 := by
      rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hEv1 π v₀ hv₀]
    have hPhi_eq : mapHomotopyCategory s₀ ⋙ mapHomotopyCategory r₁ = mapHomotopyCategory Φ :=
      (mapHomotopyCategory_comp_eq s₀ r₁).symm
    have hBP_L0 : (mapHomotopyCategory Φ).obj (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) =
        (mapHomotopyCategory r₁).obj ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀).obj
          (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌)
            ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap))))) :=
      congrArg HomotopyCategory.mk (congrArg (Φ.app (op ⦋0⦌))
        ((congrArg (r₀.app (op ⦋0⦌)) hEqSrc).trans hr₀_γBaseSrc)).symm
    have hBP_L1 : (mapHomotopyCategory Φ).obj (HomotopyCategory.mk (Q.eval v₀ hv₀)) =
        (mapHomotopyCategory r₁).obj ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀).obj
          (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL))) :=
      congrArg HomotopyCategory.mk (by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hEv0 π v₀ hv₀) (op ⦋0⦌)) qL
        have h2 := congrArg (ev0.app (op ⦋0⦌)) hqL0
        exact (congrArg (r₁.app (op ⦋0⦌) ∘ s₀.app (op ⦋0⦌)) (h1.trans h2)).symm)
    have hBP_R1 : (mapHomotopyCategory r₁).obj ((𝟭 _).obj
          (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌) qL))) =
        HomotopyCategory.mk (ev1.app (op ⦋0⦌) ((R₁ π).app (op ⦋0⦌) qL)) :=
      congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hEv1 π v₀ hv₀) (op ⦋0⦌)) qL :
          r₁.app (op ⦋0⦌) ((evH π v₀ hv₀).app (op ⦋0⦌) qL) =
          ev1.app (op ⦋0⦌) ((R₁ π).app (op ⦋0⦌) qL))
    have hM0_L : (mapHomotopyCategory r₁).map ((mapHomotopyCategory s₀).map ((mapHomotopyCategory r₀).map m0)) =
        eqToHom hBP_L0.symm ≫ (mapHomotopyCategory Φ).map (Q.basePointHom v₀ hv₀) ≫ eqToHom hBP_L1 := by
      have hStep2 : ∀ {a b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
          (g : a ⟶ b), (mapHomotopyCategory r₁).map ((mapHomotopyCategory s₀).map g) =
          (mapHomotopyCategory Φ).map g := fun g ↦ by
        simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
          Functor.congr_hom hPhi_eq g
      have hR0m0 := Functor.congr_hom hC0 u0
      change (mapHomotopyCategory r₁).map ((mapHomotopyCategory s₀).map
        ((mapHomotopyCategory (evH π v₀ hv₀) ⋙ mapHomotopyCategory r₀).map u0)) = _
      rw [hR0m0]
      dsimp only [Functor.comp_map]
      rw [hStep2]
      simp only [Functor.map_comp, eqToHom_map]
      rw [hR0_u0]
      dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rfl
    have hM0_R : (mapHomotopyCategory r₁).map m0 ≫ eqToHom hBP_R1 ≫ (mapHomotopyCategory ev1).map iso1.hom =
        eqToHom (congrArg (mapHomotopyCategory r₁).obj (congrArg HomotopyCategory.mk hEqSrc)) ≫
        (mapHomotopyCategory r₁).map (homMk γBase) ≫
        eqToHom (congrArg HomotopyCategory.mk hr₁_γBaseTgt) ≫
        Q'.basePointHom v₀ hv₀ := by
      dsimp only [m0]
      rw [← hEvTri, hEvγ]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc]
      congr 2
      have hStep1 := Functor.congr_hom hC1 u1
      change eqToHom _ ≫ (mapHomotopyCategory (evH π v₀ hv₀) ⋙ mapHomotopyCategory r₁).map u1 ≫
        eqToHom hBP_R1 ≫ (mapHomotopyCategory ev1).map iso1.hom = _
      rw [hStep1]
      dsimp only [Functor.comp_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← (mapHomotopyCategory ev1).map_comp,
        hR1_u1, (mapHomotopyCategory ev1).map_comp, eqToHom_map]
      dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
      simp only [eqToHom_trans_assoc]
      rfl
    have hFinal := congrArg (fun z ↦ eqToHom hBP_L0 ≫ z ≫ eqToHom hBP_R1 ≫
      (mapHomotopyCategory ev1).map iso1.hom) hNat0
    rw [hM0_L] at hFinal
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hFinal
    rw [hM0_R] at hFinal
    have hNatEq : (mapHomotopyCategory r₁).map (ηR0.hom.app
        (HomotopyCategory.mk ((evH π v₀ hv₀).app (op ⦋0⦌)
          ((simplicialOvercategory (HcohDiag π)).δ 1 (SSet.yonedaEquiv γMap))))) ≫
        eqToHom (congrArg (mapHomotopyCategory r₁).obj (congrArg HomotopyCategory.mk hEqSrc)) ≫
        (mapHomotopyCategory r₁).map (homMk γBase) ≫
        eqToHom (congrArg HomotopyCategory.mk hr₁_γBaseTgt) ≫
        Q'.basePointHom v₀ hv₀ =
        eqToHom (congrArg ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀) ⋙
          mapHomotopyCategory r₁).obj (congrArg HomotopyCategory.mk hEqSrc)) ≫
        (mapHomotopyCategory r₁).map (ηR0.hom.app
          (HomotopyCategory.mk ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap)))) ≫
        (mapHomotopyCategory r₁).map (homMk γBase) ≫
        eqToHom (congrArg HomotopyCategory.mk hr₁_γBaseTgt) ≫
        Q'.basePointHom v₀ hv₀ := by
      have hN := congrArg (fun z ↦ (mapHomotopyCategory r₁).map z ≫
        (mapHomotopyCategory r₁).map (homMk γBase) ≫
        eqToHom (congrArg HomotopyCategory.mk hr₁_γBaseTgt) ≫
        Q'.basePointHom v₀ hv₀)
        (ηR0.hom.naturality (eqToHom (congrArg HomotopyCategory.mk hEqSrc)))
      simpa only [Functor.map_comp, eqToHom_map, Functor.comp_map, Functor.id_map,
        Category.assoc] using hN.symm
    rw [hNatEq] at hFinal
    simp only [eqToHom_trans_assoc] at hFinal
    have hEBaseEq : eBase.hom =
        eqToHom (hBP_L0.trans (congrArg ((mapHomotopyCategory r₀ ⋙ mapHomotopyCategory s₀) ⋙
          mapHomotopyCategory r₁).obj (congrArg HomotopyCategory.mk hEqSrc))) ≫
        (mapHomotopyCategory r₁).map (ηR0.hom.app
          (HomotopyCategory.mk ((simplicialOvercategory Hcoh₀).δ 1 (SSet.yonedaEquiv γBaseMap)))) ≫
        (mapHomotopyCategory r₁).map (homMk γBase) ≫
        eqToHom (congrArg HomotopyCategory.mk hr₁_γBaseTgt) := by
      dsimp only [eBase, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, asIso_hom]
      rfl
    rw [hConeEq Q Q' v₀ hv₀ hBP_L1 hBP_R1 t1_bp tQ', hEBaseEq]
    simpa only [Category.assoc] using hFinal
  -- Now upgrade the pre-truncation isomorphisms `coneIso` to `0`-truncation isomorphisms between
  -- `Φ(S)` (rebased along `eBase.inv`) and `S'`!
  obtain ⟨uBase, huBase⟩ :
      ∃ uBase : Edge (overcategoryVertex (Edge.id x'))
          (Φ.app (op ⦋0⦌) (overcategoryVertex (Edge.id x))),
        homMk uBase = eBase.inv :=
    exists_edge_of_homotopyCategory_hom eBase.inv
  let : IsIso (homMk uBase) := by rw [huBase]; infer_instance
  let hTruncΦ : ∀ {a b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
      (τ : Edge a b), IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) →
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm (τ.map Φ).edge) :=
    fun τ hτ ↦ isLocalizationMorphism_zero_map_of_categoricalEquivalences hΦ_cat τ hτ
  -- Helper: given `PointedZeroTruncData` for `Q` and `Q'`, get a pointed iso `rebase(Φ(T)) ≅ T'`.
  let truncIso {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
      (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f' π)
      (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
      (T : PointedZeroTruncData (Q.basePointEdge v₀ hv₀))
      (T' : PointedZeroTruncData (Q'.basePointEdge v₀ hv₀)) :
      { e : HomotopyCategory.mk (Φ.app (op ⦋0⦌) T.vertex.obj) ≅ HomotopyCategory.mk T'.vertex.obj //
        homMk (rebaseVertex uBase (T.vertex.map Φ)).point ≫ e.hom = homMk T'.vertex.point ∧
        homMk (T.truncEdge.map Φ) ≫ e.hom = (coneIso Q Q' v₀ hv₀).hom ≫ homMk T'.truncEdge } := by
    let TΦ : PointedZeroTruncData (rebaseVertex uBase ((Q.basePointEdge v₀ hv₀).map Φ |> fun e ↦
        ⟨Φ.app (op ⦋0⦌) (Q.eval v₀ hv₀), e⟩)).point :=
      { vertex := rebaseVertex uBase (T.vertex.map Φ)
        truncEdge := T.truncEdge.map Φ
        isLoc := hTruncΦ T.truncEdge T.isLoc
        comm := by
          rw [rebaseVertex_point, rebaseVertex_point, Category.assoc]
          congr 1
          change (mapHomotopyCategory Φ).map (homMk (Q.basePointEdge v₀ hv₀)) ≫
              (mapHomotopyCategory Φ).map (homMk T.truncEdge) =
            (mapHomotopyCategory Φ).map (homMk T.vertex.point)
          rw [← (mapHomotopyCategory Φ).map_comp, T.comm] }
    let m := truncPointedMorphism TΦ T' (coneIso Q Q' v₀ hv₀).hom (by
      rw [rebaseVertex_point, huBase, Category.assoc, EdgeLimitCone.homMk_basePointEdge]
      have h1 : homMk ((Q.basePointEdge v₀ hv₀).map Φ) =
          (mapHomotopyCategory Φ).map (Q.basePointHom v₀ hv₀) := by
        rw [← EdgeLimitCone.homMk_basePointEdge]; rfl
      rw [h1, coneIso_basePoint Q Q' v₀ hv₀, Iso.inv_hom_id_assoc])
    let : IsIso (homMk m.edge) := truncPointedMorphism_isIso TΦ T' (coneIso Q Q' v₀ hv₀) _
    exact ⟨asIso (homMk m.edge), m.pointed, truncPointedMorphism_comm TΦ T' _ _⟩
  let eRel (n : ℕ) := truncIso (S.cones.fibJoin n) (S'.cones.fibJoin n)
    (fibJoinBase n) (fibJoinBase_proj n) (S.relTrunc n) (S'.relTrunc n)
  let eDom (n : ℕ) := truncIso (S.cones.dom n) (S'.cones.dom n)
    (domBase n) (domBase_proj n) (S.domTrunc n) (S'.domTrunc n)
  let ePull (n : ℕ) := truncIso (S.cones.pull n) (S'.cones.pull n)
    (pullBase n) (pullBase_proj n) (S.pullTrunc n) (S'.pullTrunc n)
  -- Commutativity of `coneIso` with `rawI`, `rawJ`, `rawδ`.
  have hRawJ (n : ℕ) : (mapHomotopyCategory Φ).map (S.cones.rawJ n) ≫
      (coneIso (S.cones.pull n) (S'.cones.pull n) (pullBase n) (pullBase_proj n)).hom =
      (coneIso (S.cones.dom n) (S'.cones.dom n) (domBase n) (domBase_proj n)).hom ≫ S'.cones.rawJ n :=
    coneIso_res (S.cones.dom n) (S.cones.pull n) (S'.cones.dom n) (S'.cones.pull n)
      (pullToDom n) (by unfold pullToDom; exact arrowShapeMap_proj _ _ _)
      (domBase n) (domBase_proj n) (pullBase n) (pullBase_proj n) (pullToDom_base n)
  have hRawI (n : ℕ) : (mapHomotopyCategory Φ).map (S.cones.rawI n) ≫
      (coneIso (S.cones.dom n) (S'.cones.dom n) (domBase n) (domBase_proj n)).hom =
      (coneIso (S.cones.fibJoin n) (S'.cones.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom ≫
        S'.cones.rawI n := by
    have h1 := coneIso_res (S.cones.fibJoin n) (S.cones.fibArrow n)
      (S'.cones.fibJoin n) (S'.cones.fibArrow n)
      (fibArrowToJoin n) (fibArrowToJoin_proj n)
      (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n) (fibArrowToJoin_base n)
    have h2 := coneIso_res (S.cones.fibArrow n) (S.cones.hemiTgt n)
      (S'.cones.fibArrow n) (S'.cones.hemiTgt n)
      (hemiTgtToFibArrow n) (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
      (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n) (hemiTgtToFibArrow_base n)
    have h3 := coneIso_res (S.cones.hemiTgt n) (S.cones.dom n)
      (S'.cones.hemiTgt n) (S'.cones.dom n)
      (domToHemiTgt n) (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n)
    let a1 := (S.cones.fibJoin n).res (S.cones.fibArrow n) (fibArrowToJoin n)
      (fibArrowToJoin_proj n) (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n)
      (fibArrowBase_proj n) (fibArrowToJoin_base n)
    let a2 := (S.cones.fibArrow n).res (S.cones.hemiTgt n) (hemiTgtToFibArrow n)
      (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
      (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (hemiTgtToFibArrow_base n)
    let a3 := (S.cones.hemiTgt n).res (S.cones.dom n) (domToHemiTgt n)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (hemiTgtBase n) (hemiTgtBase_proj n) (domBase n) (domBase_proj n) (domToHemiTgt_base n)
    change (mapHomotopyCategory Φ).map (a1 ≫ a2 ≫ a3) ≫ _ = _
    rw [(mapHomotopyCategory Φ).map_comp, (mapHomotopyCategory Φ).map_comp,
      Category.assoc, Category.assoc, h3,
      ← Category.assoc ((mapHomotopyCategory Φ).map a2), h2, Category.assoc,
      ← Category.assoc ((mapHomotopyCategory Φ).map a1), h1, Category.assoc]
    rfl
  have hRawδ (n : ℕ) : (mapHomotopyCategory Φ).map (S.cones.rawδ n) ≫
      (coneIso (S.cones.fibJoin n) (S'.cones.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom =
      (coneIso (S.cones.pull (n + 1)) (S'.cones.pull (n + 1)) (pullBase (n + 1)) (pullBase_proj (n + 1))).hom ≫
        S'.cones.rawδ n := by
    have h1 := coneIso_res (S.cones.hemiSrc n) (S.cones.pull (n + 1))
      (S'.cones.hemiSrc n) (S'.cones.pull (n + 1))
      (pullToHemiSrc n) (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (pullBase (n + 1)) (pullBase_proj (n + 1)) (pullToHemiSrc_base n)
    have h2 := coneIso_res (S.cones.hemiSrc n) (S.cones.hemiTgt n)
      (S'.cones.hemiSrc n) (S'.cones.hemiTgt n)
      (hemiTgtToHemiSrc n) (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n) (hemiTgtToHemiSrc_base n)
    have h3 := coneIso_res (S.cones.fibArrow n) (S.cones.hemiTgt n)
      (S'.cones.fibArrow n) (S'.cones.hemiTgt n)
      (hemiTgtToFibArrow n) (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _)
      (fibArrowBase n) (fibArrowBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n) (hemiTgtToFibArrow_base n)
    have h4 := coneIso_res (S.cones.fibJoin n) (S.cones.fibArrow n)
      (S'.cones.fibJoin n) (S'.cones.fibArrow n)
      (fibArrowToJoin n) (fibArrowToJoin_proj n)
      (fibJoinBase n) (fibJoinBase_proj n) (fibArrowBase n) (fibArrowBase_proj n) (fibArrowToJoin_base n)
    have h1' : (mapHomotopyCategory Φ).map (S.cones.hemiSrcToPullIso n).inv ≫
        (coneIso (S.cones.hemiSrc n) (S'.cones.hemiSrc n) (hemiSrcBase n) (hemiSrcBase_proj n)).hom =
        (coneIso (S.cones.pull (n + 1)) (S'.cones.pull (n + 1)) (pullBase (n + 1)) (pullBase_proj (n + 1))).hom ≫
          (S'.cones.hemiSrcToPullIso n).inv :=
      iso_inv_square ((mapHomotopyCategory Φ).mapIso (S.cones.hemiSrcToPullIso n))
        (S'.cones.hemiSrcToPullIso n)
        (coneIso (S.cones.hemiSrc n) (S'.cones.hemiSrc n) (hemiSrcBase n) (hemiSrcBase_proj n))
        (coneIso (S.cones.pull (n + 1)) (S'.cones.pull (n + 1)) (pullBase (n + 1)) (pullBase_proj (n + 1)))
        h1
    have h3' : (mapHomotopyCategory Φ).map (S.cones.fibArrowToHemiTgtIso n).inv ≫
        (coneIso (S.cones.fibArrow n) (S'.cones.fibArrow n) (fibArrowBase n) (fibArrowBase_proj n)).hom =
        (coneIso (S.cones.hemiTgt n) (S'.cones.hemiTgt n) (hemiTgtBase n) (hemiTgtBase_proj n)).hom ≫
          (S'.cones.fibArrowToHemiTgtIso n).inv :=
      iso_inv_square ((mapHomotopyCategory Φ).mapIso (S.cones.fibArrowToHemiTgtIso n))
        (S'.cones.fibArrowToHemiTgtIso n)
        (coneIso (S.cones.fibArrow n) (S'.cones.fibArrow n) (fibArrowBase n) (fibArrowBase_proj n))
        (coneIso (S.cones.hemiTgt n) (S'.cones.hemiTgt n) (hemiTgtBase n) (hemiTgtBase_proj n))
        h3
    have h4' : (mapHomotopyCategory Φ).map (S.cones.fibJoinToArrowIso n).inv ≫
        (coneIso (S.cones.fibJoin n) (S'.cones.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom =
        (coneIso (S.cones.fibArrow n) (S'.cones.fibArrow n) (fibArrowBase n) (fibArrowBase_proj n)).hom ≫
          (S'.cones.fibJoinToArrowIso n).inv :=
      iso_inv_square ((mapHomotopyCategory Φ).mapIso (S.cones.fibJoinToArrowIso n))
        (S'.cones.fibJoinToArrowIso n)
        (coneIso (S.cones.fibJoin n) (S'.cones.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n))
        (coneIso (S.cones.fibArrow n) (S'.cones.fibArrow n) (fibArrowBase n) (fibArrowBase_proj n))
        h4
    let b1 := (S.cones.hemiSrcToPullIso n).inv
    let b2 := (S.cones.hemiSrc n).res (S.cones.hemiTgt n) (hemiTgtToHemiSrc n)
      (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
      (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (hemiTgtToHemiSrc_base n)
    let b3 := (S.cones.fibArrowToHemiTgtIso n).inv
    let b4 := (S.cones.fibJoinToArrowIso n).inv
    change (mapHomotopyCategory Φ).map (b1 ≫ b2 ≫ b3 ≫ b4) ≫ _ = _
    rw [(mapHomotopyCategory Φ).map_comp, (mapHomotopyCategory Φ).map_comp,
      (mapHomotopyCategory Φ).map_comp, Category.assoc, Category.assoc, Category.assoc, h4',
      ← Category.assoc ((mapHomotopyCategory Φ).map b3), h3', Category.assoc,
      ← Category.assoc ((mapHomotopyCategory Φ).map b2), h2, Category.assoc,
      ← Category.assoc ((mapHomotopyCategory Φ).map b1), h1',
      Category.assoc]
    rfl
  -- Commutativity of `eRel`, `eDom`, `ePull` with `iMap`, `jMap`, `δMap`!
  have hCommTrunc : ∀ {K₁ K₂ : SSet.{u}} {π₁ : K₁ ⟶ (Δ[1] : SSet.{u})} {π₂ : K₂ ⟶ (Δ[1] : SSet.{u})}
      (Q₁ : EdgeLimitCone f π₁) (Q₁' : EdgeLimitCone f' π₁)
      (Q₂ : EdgeLimitCone f π₂) (Q₂' : EdgeLimitCone f' π₂)
      (v₁ : K₁ _⦋0⦌) (hv₁ : π₁.app (op ⦋0⦌) v₁ = stdSimplex.obj₀Equiv.symm 0)
      (v₂ : K₂ _⦋0⦌) (hv₂ : π₂.app (op ⦋0⦌) v₂ = stdSimplex.obj₀Equiv.symm 0)
      (T₁ : PointedZeroTruncData (Q₁.basePointEdge v₁ hv₁))
      (T₁' : PointedZeroTruncData (Q₁'.basePointEdge v₁ hv₁))
      (T₂ : PointedZeroTruncData (Q₂.basePointEdge v₂ hv₂))
      (T₂' : PointedZeroTruncData (Q₂'.basePointEdge v₂ hv₂))
      (φ : HomotopyCategory.mk (Q₁.eval v₁ hv₁) ⟶ HomotopyCategory.mk (Q₂.eval v₂ hv₂))
      (φ' : HomotopyCategory.mk (Q₁'.eval v₁ hv₁) ⟶ HomotopyCategory.mk (Q₂'.eval v₂ hv₂))
      (hφ : homMk (Q₁.basePointEdge v₁ hv₁) ≫ φ = homMk (Q₂.basePointEdge v₂ hv₂))
      (hφ' : homMk (Q₁'.basePointEdge v₁ hv₁) ≫ φ' = homMk (Q₂'.basePointEdge v₂ hv₂))
      (hSq : (mapHomotopyCategory Φ).map φ ≫ (coneIso Q₂ Q₂' v₂ hv₂).hom =
        (coneIso Q₁ Q₁' v₁ hv₁).hom ≫ φ'),
      homMk (rebaseMorphism uBase ((truncPointedMorphism T₁ T₂ φ hφ).map Φ)).edge ≫
        (truncIso Q₂ Q₂' v₂ hv₂ T₂ T₂').val.hom =
      (truncIso Q₁ Q₁' v₁ hv₁ T₁ T₁').val.hom ≫ homMk (truncPointedMorphism T₁' T₂' φ' hφ').edge := by
    intro K₁ K₂ π₁ π₂ Q₁ Q₁' Q₂ Q₂' v₁ hv₁ v₂ hv₂ T₁ T₁' T₂ T₂' φ φ' hφ hφ' hSq
    have hBij := ((isLocalizationMorphism_zero_iff_bijective (T₁.truncEdge.map Φ)).1
      (hTruncΦ T₁.truncEdge T₁.isLoc)).2 T₂'.vertex.obj T₂'.isTruncatedObject
    apply hBij.1
    change homMk (T₁.truncEdge.map Φ) ≫ _ = homMk (T₁.truncEdge.map Φ) ≫ _
    have hC : homMk (T₁.truncEdge.map Φ) ≫
        homMk (rebaseMorphism uBase ((truncPointedMorphism T₁ T₂ φ hφ).map Φ)).edge =
        (mapHomotopyCategory Φ).map φ ≫ homMk (T₂.truncEdge.map Φ) := by
      change (mapHomotopyCategory Φ).map (homMk T₁.truncEdge) ≫
          (mapHomotopyCategory Φ).map (homMk (truncPointedMorphism T₁ T₂ φ hφ).edge) =
        (mapHomotopyCategory Φ).map φ ≫ (mapHomotopyCategory Φ).map (homMk T₂.truncEdge)
      rw [← (mapHomotopyCategory Φ).map_comp, ← (mapHomotopyCategory Φ).map_comp,
        truncPointedMorphism_comm T₁ T₂ φ hφ]
    calc homMk (T₁.truncEdge.map Φ) ≫
            homMk (rebaseMorphism uBase ((truncPointedMorphism T₁ T₂ φ hφ).map Φ)).edge ≫
              (truncIso Q₂ Q₂' v₂ hv₂ T₂ T₂').val.hom
        = (homMk (T₁.truncEdge.map Φ) ≫
            homMk (rebaseMorphism uBase ((truncPointedMorphism T₁ T₂ φ hφ).map Φ)).edge) ≫
            (truncIso Q₂ Q₂' v₂ hv₂ T₂ T₂').val.hom := (Category.assoc _ _ _).symm
      _ = (mapHomotopyCategory Φ).map φ ≫ homMk (T₂.truncEdge.map Φ) ≫
            (truncIso Q₂ Q₂' v₂ hv₂ T₂ T₂').val.hom := by rw [hC, Category.assoc]
      _ = ((mapHomotopyCategory Φ).map φ ≫ (coneIso Q₂ Q₂' v₂ hv₂).hom) ≫
            homMk T₂'.truncEdge := by
            rw [(truncIso Q₂ Q₂' v₂ hv₂ T₂ T₂').property.2, Category.assoc]
      _ = (coneIso Q₁ Q₁' v₁ hv₁).hom ≫ φ' ≫ homMk T₂'.truncEdge := by
            rw [hSq, Category.assoc]
      _ = (coneIso Q₁ Q₁' v₁ hv₁).hom ≫ homMk T₁'.truncEdge ≫
            homMk (truncPointedMorphism T₁' T₂' φ' hφ').edge := by
            rw [truncPointedMorphism_comm T₁' T₂' φ' hφ']
      _ = ((coneIso Q₁ Q₁' v₁ hv₁).hom ≫ homMk T₁'.truncEdge) ≫
            homMk (truncPointedMorphism T₁' T₂' φ' hφ').edge := (Category.assoc _ _ _).symm
      _ = homMk (T₁.truncEdge.map Φ) ≫ (truncIso Q₁ Q₁' v₁ hv₁ T₁ T₁').val.hom ≫
            homMk (truncPointedMorphism T₁' T₂' φ' hφ').edge :=
            (congrArg (· ≫ homMk (truncPointedMorphism T₁' T₂' φ' hφ').edge)
              (truncIso Q₁ Q₁' v₁ hv₁ T₁ T₁').property.2.symm).trans (Category.assoc _ _ _)
  have hI (n : ℕ) := hCommTrunc (S.cones.fibJoin n) (S'.cones.fibJoin n) (S.cones.dom n) (S'.cones.dom n)
    (fibJoinBase n) (fibJoinBase_proj n) (domBase n) (domBase_proj n)
    (S.relTrunc n) (S'.relTrunc n) (S.domTrunc n) (S'.domTrunc n)
    (S.cones.rawI n) (S'.cones.rawI n)
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S.cones.basePoint_comp_rawI n)
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S'.cones.basePoint_comp_rawI n)
    (hRawI n)
  have hJ (n : ℕ) := hCommTrunc (S.cones.dom n) (S'.cones.dom n) (S.cones.pull n) (S'.cones.pull n)
    (domBase n) (domBase_proj n) (pullBase n) (pullBase_proj n)
    (S.domTrunc n) (S'.domTrunc n) (S.pullTrunc n) (S'.pullTrunc n)
    (S.cones.rawJ n) (S'.cones.rawJ n)
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S.cones.basePoint_comp_rawJ n)
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S'.cones.basePoint_comp_rawJ n)
    (hRawJ n)
  have hD (n : ℕ) := hCommTrunc (S.cones.pull (n + 1)) (S'.cones.pull (n + 1))
    (S.cones.fibJoin n) (S'.cones.fibJoin n)
    (pullBase (n + 1)) (pullBase_proj (n + 1)) (fibJoinBase n) (fibJoinBase_proj n)
    (S.pullTrunc (n + 1)) (S'.pullTrunc (n + 1)) (S.relTrunc n) (S'.relTrunc n)
    (S.cones.rawδ n) (S'.cones.rawδ n)
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S.cones.basePoint_comp_rawδ n)
    (by rw [EdgeLimitCone.homMk_basePointEdge, EdgeLimitCone.homMk_basePointEdge]; exact S'.cones.basePoint_comp_rawδ n)
    (hRawδ n)
  -- Transport exactness along `Φ`, rebase along `uBase`, and transfer across `(eRel, eDom, ePull)`!
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact RelativeHomotopySeq.isExactPointedPair_of_pointedIso
      (isExactPointedPair_rebase uBase (IsExactPointedPair.map_of_categoricalEquivalences hΦ_cat (hExact.1 n)))
      (eRel n).val (eDom n).val (ePull n).val (hI n) (hJ n) (ePull n).property.1
  · exact RelativeHomotopySeq.isExactPointedPair_of_pointedIso
      (isExactPointedPair_rebase uBase (IsExactPointedPair.map_of_categoricalEquivalences hΦ_cat (hExact.2.1 n)))
      (ePull (n + 1)).val (eRel n).val (eDom n).val (hD n) (hI n) (eDom n).property.1
  · exact RelativeHomotopySeq.isExactPointedPair_of_pointedIso
      (isExactPointedPair_rebase uBase (IsExactPointedPair.map_of_categoricalEquivalences hΦ_cat (hExact.2.2 n)))
      (eDom (n + 1)).val (ePull (n + 1)).val (eRel n).val (hJ (n + 1)) (hD n) (eRel n).property.1

set_option maxHeartbeats 600000 in
/-- **Equivalence-square transport for `RelativeHomotopySeq`**:
for any equivalence square `H : Δ[1] ⊗ Δ[1] ⟶ C` (`IsEquivalenceCylinder H`) from
`f : Edge x y` (`ι₀ ≫ H = f`) to `f' : Edge x' y'` (`ι₁ ≫ H = f'`), exactness of
`RelativeHomotopySeq f` is equivalent to exactness of `RelativeHomotopySeq f'`. -/
theorem RelativeHomotopySeq.exactness_iff_of_equivalenceSquare {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {f' : Edge x' y'}
    (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hH : IsEquivalenceCylinder H)
    (h₀ : SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm f.edge)
    (h₁ : SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm f'.edge)
    (S : RelativeHomotopySeq f) (S' : RelativeHomotopySeq f') :
    ((∀ n, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
      (∀ n, IsExactPointedPair (S.δMap n) (S.iMap n)) ∧
      (∀ n, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n))) ↔
    ((∀ n, IsExactPointedPair (S'.iMap n) (S'.jMap n)) ∧
      (∀ n, IsExactPointedPair (S'.δMap n) (S'.iMap n)) ∧
      (∀ n, IsExactPointedPair (S'.jMap (n + 1)) (S'.δMap n))) := by
  let e : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso.{u} :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (curry H))).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hH
  obtain ⟨F, hF⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (curry H)).1 hInv
  change e ≫ F = curry H at hF
  let Hcoh : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ C := uncurry F
  have hHcoh : ((Δ[1] : SSet.{u}) ◁ e) ≫ Hcoh = H := by
    dsimp only [Hcoh]; rw [← uncurry_natural_left, hF, uncurry_curry]
  have he₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      SSet.const SSet.coherentIso.x₀ := by
    have hface : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const SSet.coherentIso.x₀ := by
      dsimp only [e]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← stdSimplex.δ_one_eq_const,
      Category.assoc, hface, SSet.comp_const]
  have he₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      SSet.const SSet.coherentIso.x₁ := by
    have hface : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const SSet.coherentIso.x₁ := by
      dsimp only [e]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← stdSimplex.δ_zero_eq_const,
      Category.assoc, hface, SSet.comp_const]
  have hHcoh₀ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) ≫ Hcoh =
      SSet.yonedaEquiv.symm f.edge := by
    have hL : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ ((Δ[1] : SSet.{u}) ◁ e) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa only [Category.assoc, whiskerLeft_snd, lift_snd, SSet.ι₀_snd_assoc] using he₀
    rw [← hL, Category.assoc, hHcoh, h₀]
  have hHcoh₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) ≫ Hcoh =
      SSet.yonedaEquiv.symm f'.edge := by
    have hL : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ ((Δ[1] : SSet.{u}) ◁ e) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa only [Category.assoc, whiskerLeft_snd, lift_snd, SSet.ι₁_snd_assoc] using he₁
    rw [← hL, Category.assoc, hHcoh, h₁]
  obtain ⟨sw, hsw0, hsw1⟩ := exists_coherentIsoSwap.{u}
  let Hcoh' : (Δ[1] : SSet.{u}) ⊗ SSet.coherentIso.{u} ⟶ C := ((Δ[1] : SSet.{u}) ◁ sw) ≫ Hcoh
  have hHcoh'₀ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) ≫ Hcoh' =
      SSet.yonedaEquiv.symm f'.edge := by
    dsimp only [Hcoh']
    rw [← Category.assoc]
    have hL : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) ≫ ((Δ[1] : SSet.{u}) ◁ sw) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), Category.assoc, hsw0,
          SSet.comp_const, CartesianMonoidalCategory.lift_snd]
    rw [hL, hHcoh₁]
  have hHcoh'₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) ≫ Hcoh' =
      SSet.yonedaEquiv.symm f.edge := by
    dsimp only [Hcoh']
    rw [← Category.assoc]
    have hL : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) ≫ ((Δ[1] : SSet.{u}) ◁ sw) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
          ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), Category.assoc, hsw1,
          SSet.comp_const, CartesianMonoidalCategory.lift_snd]
    rw [hL, hHcoh₀]
  exact ⟨exactness_of_coherentSquare Hcoh hHcoh₀ hHcoh₁ S S',
    exactness_of_coherentSquare Hcoh' hHcoh'₀ hHcoh'₁ S' S⟩

end EquivalenceSquareTransport

/-! ### Section 4: Exactness for every morphism in `spaces.{u}` -/

section SpacesGeneralExactness

set_option maxHeartbeats 600000 in
/-- **Exactness of `RelativeHomotopySeq f` for EVERY morphism `f : Edge x y` in `spaces.{u}`**
at all three positions in every degree `n : ℕ`. -/
theorem isExact_of_edge_spaces {x y : (spaces.{u}) _⦋0⦌} {f : Edge x y}
    (S : RelativeHomotopySeq f) :
    (∀ n : ℕ, IsExactPointedPair (S.iMap n) (S.jMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.δMap n) (S.iMap n)) ∧
    (∀ n : ℕ, IsExactPointedPair (S.jMap (n + 1)) (S.δMap n)) := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let g : X ⟶ Y := spacesHom f
  have hg : spacesEdgeOfHom g = f := spacesEdgeOfHom_spacesHom f
  -- Factor `g.hom : X.obj ⟶ Y.obj` as a trivial cofibration `fac.i` followed by a Kan fibration `fac.p`.
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let fac := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) g.hom
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  let : Fibration fac.p := (SSet.modelCategoryQuillen.fibration_iff fac.p).2 fac.hp
  let : fac.Z.KanComplex := isFibrant_of_fibration fac.p
  let M : KanCat.{u} := KanCat.of fac.Z
  let j : X ⟶ M := ObjectProperty.homMk fac.i
  let p : M ⟶ Y := ObjectProperty.homMk fac.p
  have hjp : j ≫ p = g := by ext1; exact fac.fac
  have hWeakJ : WeakEquivalence fac.i :=
    (HomotopicalAlgebra.weakEquivalence_iff fac.i).2 fac.hi.2
  have hIsoJ : IsIso (homMk (spacesEdgeOfHom j)) := by
    have h1 := isIso_homMk_spacesEdge fac.i ((weakEquivalence_iff fac.i).1 hWeakJ)
    exact isIso_homMk_of_edge_eq (spacesEdge fac.i) (spacesEdgeOfHom j)
      (congrArg Edge.edge (spacesEdge_eq_spacesEdgeOfHom fac.i)) h1
  have hComp : homMk f ≫ homMk (Edge.id (spaces.vertexEquiv.symm Y)) =
      homMk (spacesEdgeOfHom j) ≫ homMk (spacesEdgeOfHom p) := by
    rw [HomotopyCategory.homMk_id, Category.comp_id, ← hg, ← hjp]
    exact (HomotopyCategory.homMk_comp_homMk (spacesCompStruct j p)).symm
  obtain ⟨H, hH₀', hHt', hHb', hH₁'⟩ :=
    DisjointCoproductPullback.exists_square_of_commuting_edges f (spacesEdgeOfHom j)
      (Edge.id (spaces.vertexEquiv.symm Y)) (spacesEdgeOfHom p) hComp
  have hSideEqs :
      (DisjointCoproductPullback.upperSide = (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.bottomSide = (SSet.ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1])) ∧
      (DisjointCoproductPullback.leftSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1}))) ∧
      (DisjointCoproductPullback.rightSide =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1}))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl))
  have hH₀ : SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm f.edge := hSideEqs.1 ▸ hH₀'
  have hH₁ : SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge := hSideEqs.2.1 ▸ hH₁'
  have hHt : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom j).edge := hSideEqs.2.2.1 ▸ hHt'
  have hHb : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H =
      SSet.yonedaEquiv.symm (Edge.id (spaces.vertexEquiv.symm Y)).edge := hSideEqs.2.2.2 ▸ hHb'
  have hHEq : IsEquivalenceCylinder H := by
    rw [isEquivalenceCylinder_iff]
    intro v
    generalize h : stdSimplex.obj₀Equiv v = k
    fin_cases k
    · have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
        change stdSimplex.obj₀Equiv v = 0 at h
        rw [← h, Equiv.symm_apply_apply]
      rw [hv]
      have hE : cylinderEdge H (stdSimplex.obj₀Equiv.symm 0) = (spacesEdgeOfHom j).edge := by
        dsimp only [cylinderEdge]; rw [hHt, Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq (spacesEdgeOfHom j) _ (by rw [Edge.mk'_edge, hE]) hIsoJ
    · have hv : v = stdSimplex.obj₀Equiv.symm 1 := by
        change stdSimplex.obj₀Equiv v = 1 at h
        rw [← h, Equiv.symm_apply_apply]
      rw [hv]
      have hE : cylinderEdge H (stdSimplex.obj₀Equiv.symm 1) =
          (Edge.id (spaces.vertexEquiv.symm Y)).edge := by
        dsimp only [cylinderEdge]; rw [hHb, Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq (Edge.id (spaces.vertexEquiv.symm Y)) _ (by rw [Edge.mk'_edge, hE])
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
  obtain ⟨Sp⟩ := RelativeHomotopySeq.nonempty_of_isInfinityTopos isInfinityTopos_spaces.{u}
    (spacesEdgeOfHom p)
  let : Fibration p.hom := ‹Fibration fac.p›
  have hExactP := isExact_of_fibration p Sp
  exact (RelativeHomotopySeq.exactness_iff_of_equivalenceSquare H hHEq hH₀ hH₁ S Sp).2
    ⟨hExactP.1, hExactP.2.2, hExactP.2.1⟩

end SpacesGeneralExactness

end

end HigherToposTheory.RelativeHomotopySequence

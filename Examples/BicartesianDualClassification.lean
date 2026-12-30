module

import HigherToposTheory.Chapter3.BicartesianDualClassification
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.NerveProductComparison
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors

/-!
# Examples for HTT Warning 3.3.2.4 (`BicartesianDualClassification`)

This file exercises the public API of
`HigherToposTheory.Chapter3.BicartesianDualClassification` with four concrete examples:

1. **Positive asymmetric witness (`asymmetricProjection.{0} : Δ[2] ⟶ Δ[1]`)**:
   - `σ₁ : Δ[2] ⟶ Δ[1]` is a biCartesian fibration whose strict fibers are `Δ[0]` (over `0`)
     and `Δ[1]` (over `1`).
   - Along the nondegenerate edge `𝟙 Δ[1]`, its coCartesian pushforward `e_!` and Cartesian
     pullback `e^*` form an adjunction `e_! ⊣ e^*`, yet neither `e_!` nor `e^*` is a categorical
     equivalence.
   - It is classified both by a contravariant functor `χCart : (Δ[1])↑ ⟶ catInfinity.{0}.op`
     (`ClassifiesAsCartesian`) and by a literal covariant functor
     `χCocart : (Δ[1])↑ ⟶ catInfinity.{0}` (`ClassifiesAsCocartesian`), and neither classifying
     edge functor is a categorical equivalence — witnessing HTT Warning 3.3.2.4 that the two
     classifications carry non-equivalent adjoint transitions (`e_! ⊣ e^*`) rather than mutually
     inverse equivalences.
2. **Positive symmetric boundary contrast (`trivialProjection (Δ[1] : SSet.{0})`)**:
   - For the non-Kan, non-discrete quasicategory `C = Δ[1]`, the trivial biCartesian fibration
     `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` admits both literal classifying functors, its transitions `e_!` and
     `e^*` are mutually inverse isomorphisms with `e_! ⊣ e^*`, and both classifying edge functors
     are categorical equivalences.
3. **Negative contrast (`stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]`)**:
   - The vertex inclusion `0 ↪ Δ[1]` is a Cartesian fibration (hence admits a literal
     `ClassifiesAsCartesian` classifying functor), but fails to be a coCartesian fibration, fails
     to be a biCartesian fibration, and admits no `ClassifiesAsCocartesian` classifying functor.
4. **Moving non-self-dual biCartesian witness (`movingProjection : nerve TotalE ⟶ nerve (Fin 2)`)**:
   - Adapted from Yonoha's finite poset witness on PR `#1698`
     (`https://github.com/higher-category-formalization/higher-topos-theory/pull/1698#issuecomment-8024746150`),
     using the opposite-fiber obstruction pattern from `Examples/QuasicategoryRelativeNerveClassification.lean`.
   - Fiber `A = {s₀ < s₁}` over `0`, non-self-dual V-poset fiber `B = {t₀ < tₐ, t₀ < t_b}` over `1`,
     monotone adjoint pair `L ⊣ R` (`L(s₀) = t₀, L(s₁) = tₐ`; `R(t₀) = R(t_b) = s₀, R(tₐ) = s₁`),
     total poset `TotalE = A ⊕ B` with crossing relation `s ≤ t ↔ L(s) ≤ t ↔ s ≤ R(t)`.
   - Proves `movingProjection` is a biCartesian fibration with negative crossing-edge controls
     (`s₀ → t_b` is Cartesian but not coCartesian; `s₀ → tₐ` is neither), explicit cylinder
     witnesses identifying `nerveMap L` as `IsAssociatedLeft` and `nerveMap R` as
     `IsAssociatedRight` with `nerveMap L ⊣ nerveMap R` and neither an equivalence,
     non-self-duality of `nerve PosetB`, a strict isomorphism
     `nerve TotalE ≅ relativeNerve movingDiagram` over `nerve (Fin 2)`, and a sharp separation
     between the **corrected Hub `#3655` / Book `#939` coCartesian convention**
     (`ClassifiesAsCocartesianDiagram movingProjection movingDiagram _` holds) and the
     **literal printed HTT Definition 3.3.2.2 convention**
     (`ClassifiesAsCocartesian movingProjection (strictQuasicategoryDiagramNerve movingDiagram _)`
     fails, while the objectwise-opposite diagram `movingDiagram ⋙ SSet.opFunctor` succeeds).
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.BicartesianDualClassification
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Part 1: Positive asymmetric witness (`asymmetricProjection : Δ[2] ⟶ Δ[1]`) -/

/-- The asymmetric biCartesian fibration `σ₁ : Δ[2] ⟶ Δ[1]` witnesses HTT Warning 3.3.2.4:
it is classified both as a Cartesian fibration (`χCart`) and as a literal coCartesian fibration
(`χCocart`), its transitions along `𝟙 Δ[1]` form an adjunction `e_! ⊣ e^*`, neither transition
is a categorical equivalence, neither classifying edge functor is a categorical equivalence, and no
morphism between the fibers in either direction is a categorical equivalence. -/
theorem bicartesianDualClassification_asymmetricWitness :
    IsBicartesianFibration asymmetricProjection.{0} ∧
    Nonempty (correspondenceFiber asymmetricProjection.{0} 0 ≅ (Δ[0] : SSet.{0})) ∧
    Nonempty (correspondenceFiber asymmetricProjection.{0} 1 ≅ (Δ[1] : SSet.{0})) ∧
    (∃ (e_shriek : pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback asymmetricProjection.{0} (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge asymmetricProjection.{0} (𝟙 Δ[1])).IsAssociatedLeft e_shriek ∧
      (IntervalCorrespondence.ofEdge asymmetricProjection.{0} (𝟙 Δ[1])).IsAssociatedRight e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      ¬ SSet.categoricalEquivalences e_shriek ∧
      ¬ SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian asymmetricProjection.{0} χCart ∧
      ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0},
      ClassifiesAsCocartesian asymmetricProjection.{0} χCocart ∧
      ¬ SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) ∧
    (∀ f : correspondenceFiber asymmetricProjection.{0} 0 ⟶
        correspondenceFiber asymmetricProjection.{0} 1,
      ¬ SSet.categoricalEquivalences f) ∧
    (∀ g : correspondenceFiber asymmetricProjection.{0} 1 ⟶
        correspondenceFiber asymmetricProjection.{0} 0,
      ¬ SSet.categoricalEquivalences g) := by
  obtain ⟨hBi, hAdj, hCart, hCocart⟩ := asymmetricProjection_dualClassification_nonEquivalence.{0}
  obtain ⟨hNo01, hNo10⟩ := not_exists_categoricalEquivalence_asymmetricFibers.{0}
  exact ⟨hBi, ⟨asymmetricFiberZeroIso.{0}⟩, ⟨asymmetricFiberOneIso.{0}⟩,
    hAdj, hCart, hCocart, hNo01, hNo10⟩

/-! ### Part 2: Positive symmetric boundary contrast (`Δ[1] ⊗ Δ[1] ⟶ Δ[1]`) -/

/-- On the non-Kan, non-discrete quasicategory fiber `Δ[1]`, the trivial biCartesian fibration
`trivialProjection Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sits on the symmetric equivalence boundary:
`e_!` and `e^*` are mutually inverse isomorphisms with `e_! ⊣ e^*`, both literal classifying
functors exist, and both classifying edge functors are categorical equivalences. -/
theorem bicartesianDualClassification_trivialBoundary :
    IsBicartesianFibration (trivialProjection (Δ[1] : SSet.{0})) ∧
    Nonempty (correspondenceFiber (trivialProjection (Δ[1] : SSet.{0})) 0 ≅ (Δ[1] : SSet.{0})) ∧
    Nonempty (correspondenceFiber (trivialProjection (Δ[1] : SSet.{0})) 1 ≅ (Δ[1] : SSet.{0})) ∧
    (∃ (e_shriek : pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 0) ⟶
          pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 1))
       (e_star : pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 1) ⟶
          pullback (trivialProjection (Δ[1] : SSet.{0})) (edgeEndpointPoint (𝟙 Δ[1]) 0)),
      (IntervalCorrespondence.ofEdge (trivialProjection (Δ[1] : SSet.{0})) (𝟙 Δ[1])).IsAssociatedLeft
        e_shriek ∧
      (IntervalCorrespondence.ofEdge (trivialProjection (Δ[1] : SSet.{0})) (𝟙 Δ[1])).IsAssociatedRight
        e_star ∧
      IsQuasicategoryLeftAdjoint e_shriek e_star ∧
      e_shriek ≫ e_star = 𝟙 _ ∧
      e_star ≫ e_shriek = 𝟙 _ ∧
      SSet.categoricalEquivalences e_shriek ∧
      SSet.categoricalEquivalences e_star) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian (trivialProjection (Δ[1] : SSet.{0})) χCart ∧
      SSet.categoricalEquivalences (cartesianEdgeFunctor χCart (𝟙 Δ[1]))) ∧
    (∃ χCocart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0},
      ClassifiesAsCocartesian (trivialProjection (Δ[1] : SSet.{0})) χCocart ∧
      SSet.categoricalEquivalences (cocartesianEdgeFunctor χCocart (𝟙 Δ[1]))) := by
  obtain ⟨hBi, hAdj, hCart, hCocart⟩ :=
    trivialProjection_dualClassification_equivalence (Δ[1] : SSet.{0})
  exact ⟨hBi, ⟨trivialFiberIso (Δ[1] : SSet.{0}) 0⟩, ⟨trivialFiberIso (Δ[1] : SSet.{0}) 1⟩,
    hAdj, hCart, hCocart⟩

/-! ### Part 3: Negative contrast (`δ₁ : Δ[0] ⟶ Δ[1]`, Cartesian but not coCartesian) -/

private def uliftDeltaOneOrderHom : ULift.{0} (Fin 1) →o ULift.{0} (Fin 2) where
  toFun x := ULift.up ((SimplexCategory.δ (1 : Fin 2)).toOrderHom x.down)
  monotone' _ _ h := (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone h

private theorem stdSimplex_δ_one_eq_nerveMap :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      (stdSimplex.isoNerve 0).hom ≫
        nerveMap uliftDeltaOneOrderHom.monotone.functor ≫
        (stdSimplex.isoNerve 1).inv := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  rfl

/-- The inclusion `δ₁ : Δ[0] ⟶ Δ[1]` of the initial vertex `0` is a Cartesian fibration
(with fiber `Δ[0]` over `0` and empty fiber over `1`), so it admits a literal
`ClassifiesAsCartesian` classifying functor, yet it fails to be a coCartesian fibration,
fails to be a biCartesian fibration, and admits no `ClassifiesAsCocartesian` classifying functor. -/
theorem bicartesianDualClassification_cartesianNotCocartesian :
    IsCartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) χCart) ∧
    ¬ IsCocartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∧
    ¬ IsBicartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∧
    (∀ χCocart : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶ catInfinity.{0},
      ¬ ClassifiesAsCocartesian (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) χCocart) := by
  let p : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hCart : IsCartesianFibration p := by
    have hFib : uliftDeltaOneOrderHom.monotone.functor.IsFibered := by
      apply isFibered_orderHom_of_exists_greatest
      intro ⟨b⟩ ⟨k⟩ hk
      have hk' : k ≤ (SimplexCategory.δ (1 : Fin 2)).toOrderHom b := hk
      refine ⟨⟨b⟩, le_rfl, ?_, fun _ hx _ ↦ hx⟩
      apply congrArg ULift.up
      fin_cases b
      fin_cases k
      · rfl
      · simp [SimplexCategory.δ, Fin.succAbove] at hk'
    change IsCartesianFibration (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
    rw [stdSimplex_δ_one_eq_nerveMap]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFib)
        (isCartesianFibration_of_isIso _))
  have hNotCocart : ¬ IsCocartesianFibration p := by
    intro hCocart
    have hBi : IsBicartesianFibration p := ⟨hCart, hCocart⟩
    obtain ⟨e_shriek, _, _, _, _⟩ := hBi.exists_adjoint_edge_transitions (𝟙 (Δ[1] : SSet.{0}))
    have hPt0 : (𝟙 (Δ[0] : SSet.{0})) ≫ p =
        (𝟙 (Δ[0] : SSet.{0})) ≫ edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 0 := by
      rw [Category.id_comp, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j
      rfl
    let v₀ : (Δ[0] : SSet.{0}) ⟶ pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 0) :=
      pullback.lift (𝟙 _) (𝟙 _) hPt0
    let v₁ : (Δ[0] : SSet.{0}) ⟶ pullback p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1) :=
      v₀ ≫ e_shriek
    have hFst : v₁ ≫ pullback.fst p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hSnd : v₁ ≫ pullback.snd p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEq : p = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1 := by
      calc p = 𝟙 _ ≫ p := (Category.id_comp _).symm
        _ = (v₁ ≫ pullback.fst p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1)) ≫ p := by
              rw [hFst]
        _ = (v₁ ≫ pullback.snd p (edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1)) ≫
              edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1 := by
              rw [Category.assoc, pullback.condition, ← Category.assoc]
        _ = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{0})) 1 := by
              rw [hSnd, Category.id_comp]
    have hApp : (0 : Fin 2) = 1 :=
      congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
        stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hEq
    exact absurd hApp (by decide)
  refine ⟨hCart, exists_classifiesAsCartesian hCart, hNotCocart,
    fun hBi ↦ hNotCocart hBi.2, fun χ hχ ↦ hNotCocart hχ.isCocartesianFibration⟩

/-! ### Part 4: Moving non-self-dual biCartesian witness (adapted from Yonoha on PR `#1698`) -/

section MovingNonSelfDual

/-- Source fiber poset `A = {s₀ < s₁}`. -/
private inductive PosetA
  | s0
  | s1
  deriving DecidableEq

private def posetALe (a b : PosetA) : Prop :=
  match a, b with
  | .s0, _ => True
  | .s1, .s1 => True
  | .s1, .s0 => False

private instance : DecidableRel posetALe := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [posetALe] <;> infer_instance

private instance : PartialOrder PosetA where
  le := posetALe
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [posetALe]
  le_antisymm a b := by cases a <;> cases b <;> simp [posetALe]

private instance (a b : PosetA) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (posetALe a b))

/-- Target fiber poset `B = {t₀ < tₐ, t₀ < t_b}` (V-poset: initial element `t₀`, no terminal
element, hence non-self-dual). -/
private inductive PosetB
  | t0
  | ta
  | tb
  deriving DecidableEq

private def posetBLe (a b : PosetB) : Prop :=
  match a, b with
  | .t0, _ => True
  | .ta, .ta => True
  | .tb, .tb => True
  | _, _ => False

private instance : DecidableRel posetBLe := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [posetBLe] <;> infer_instance

private instance : PartialOrder PosetB where
  le := posetBLe
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [posetBLe]
  le_antisymm a b := by cases a <;> cases b <;> simp [posetBLe]

private instance (a b : PosetB) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (posetBLe a b))

/-- Left adjoint `L : A →o B` sending `s₀ ↦ t₀`, `s₁ ↦ tₐ`. -/
private def movingL : PosetA →o PosetB where
  toFun := fun a ↦ match a with
    | .s0 => .t0
    | .s1 => .ta
  monotone' a b h := by cases a <;> cases b <;> trivial

/-- Right adjoint `R : B →o A` sending `t₀, t_b ↦ s₀`, `tₐ ↦ s₁`. -/
private def movingR : PosetB →o PosetA where
  toFun := fun b ↦ match b with
    | .t0 => .s0
    | .ta => .s1
    | .tb => .s0
  monotone' a b h := by cases a <;> cases b <;> trivial

private theorem movingGalois : GaloisConnection movingL movingR := by
  intro s t
  cases s <;> cases t <;> decide

/-- Total poset `TotalE = A ⨿ B` with crossing relation `inl s ≤ inr t ↔ L s ≤ t ↔ s ≤ R t`. -/
private inductive TotalE
  | inl (s : PosetA)
  | inr (t : PosetB)
  deriving DecidableEq

private def totalELe (x y : TotalE) : Prop :=
  match x, y with
  | .inl s, .inl s' => s ≤ s'
  | .inr t, .inr t' => t ≤ t'
  | .inl s, .inr t => movingL s ≤ t
  | .inr _, .inl _ => False

private instance : DecidableRel totalELe := fun x y ↦ by
  cases x <;> cases y <;> dsimp only [totalELe] <;> infer_instance

private instance : PartialOrder TotalE where
  le := totalELe
  le_refl x := by
    cases x with
    | inl s => exact le_refl s
    | inr t => exact le_refl t
  le_trans x y z hxy hyz := by
    cases x with
    | inl s =>
      cases y with
      | inl s' => cases z with
        | inl s'' => exact le_trans hxy hyz
        | inr t => exact le_trans (movingL.monotone hxy) hyz
      | inr t => cases z with
        | inl s' => exact False.elim hyz
        | inr t' => exact le_trans hxy hyz
    | inr t =>
      cases y with
      | inl s => exact False.elim hxy
      | inr t' => cases z with
        | inl s => exact False.elim hyz
        | inr t'' => exact le_trans hxy hyz
  le_antisymm x y h1 h2 := by
    cases x with
    | inl s =>
      cases y with
      | inl s' => congr 1; exact le_antisymm h1 h2
      | inr t => exact False.elim h2
    | inr t =>
      cases y with
      | inl s => exact False.elim h1
      | inr t' => congr 1; exact le_antisymm h1 h2

private instance (x y : TotalE) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (totalELe x y))

/-- Projection `p₀ : TotalE →o Fin 2` collapsing `A` to `0` and `B` to `1`. -/
private def movingProjOrder : TotalE →o Fin 2 where
  toFun := fun x ↦ match x with
    | .inl _ => 0
    | .inr _ => 1
  monotone' x y h := by
    cases x <;> cases y
    · exact le_rfl
    · exact show (0 : Fin 2) ≤ 1 by decide
    · exact False.elim h
    · exact le_rfl

/-- Globally monotone projection `TotalE →o PosetB` sending `inl s ↦ L s` and `inr t ↦ t`. -/
private def totalEToB : TotalE →o PosetB where
  toFun := fun x ↦ match x with
    | .inl s => movingL s
    | .inr t => t
  monotone' x y h := by
    cases x with
    | inl s =>
      cases y with
      | inl s' => exact movingL.monotone h
      | inr t => exact h
    | inr t =>
      cases y with
      | inl s => exact False.elim h
      | inr t' => exact h

/-- The moving non-self-dual simplicial projection `N(TotalE) ⟶ N(Fin 2)`. -/
private abbrev movingProjection : nerve TotalE ⟶ nerve (Fin 2) :=
  nerveMap movingProjOrder.monotone.functor

/-- Nondegenerate base edge `0 → 1` in `N(Fin 2)`. -/
private abbrev movingBaseEdge : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem yonedaEquiv_movingBaseEdge :
    SSet.yonedaEquiv movingBaseEdge =
      ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
  Equiv.apply_symm_apply SSet.yonedaEquiv _

/-- Canonical isomorphism `Δ[1] ≅ nerve (Fin 2)` in `SSet.{0}`. -/
private def deltaOneIsoNerveFin2 : (Δ[1] : SSet.{0}) ≅ nerve (Fin 2) :=
  stdSimplex.isoNerve 1 ≪≫
    { hom := nerveMap (OrderHom.mk ULift.down (fun _ _ h ↦ h) : ULift.{0} (Fin 2) →o Fin 2).monotone.functor
      inv := nerveMap (OrderHom.mk ULift.up (fun _ _ h ↦ h) : Fin 2 →o ULift.{0} (Fin 2)).monotone.functor
      hom_inv_id := rfl
      inv_hom_id := rfl }

set_option backward.isDefEq.respectTransparency false in
private theorem movingBaseEdge_eq_iso : movingBaseEdge = deltaOneIsoNerveFin2.hom := by
  apply SSet.yonedaEquiv.injective
  dsimp only [movingBaseEdge]
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- Helper equivalence identifying the category opposite `Pᵒᵖ` of a poset with its order dual `Pᵒᵈ`. -/
private def opToDualEquiv (P : Type 0) [PartialOrder P] : Pᵒᵖ ≌ Pᵒᵈ where
  functor :=
    { obj := fun x ↦ OrderDual.toDual x.unop
      map := fun f ↦ homOfLE (leOfHom f.unop)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun x ↦ op (OrderDual.ofDual x)
      map := fun f ↦ Opposite.op (homOfLE (leOfHom f))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private def nerveOpOrderDualIso (P : Type 0) [PartialOrder P] :
    (nerve P).op ≅ nerve Pᵒᵈ :=
  (nerveOpIso P).symm ≪≫
    { hom := nerveMap (opToDualEquiv P).functor
      inv := nerveMap (opToDualEquiv P).inverse
      hom_inv_id := rfl
      inv_hom_id := rfl }

private theorem nerveOpOrderDualIso_natural {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) :
    SSet.opFunctor.map (nerveMap f.monotone.functor) ≫ (nerveOpOrderDualIso Q).hom =
      (nerveOpOrderDualIso P).hom ≫ nerveMap f.dual.monotone.functor := by
  have h1 : SSet.opFunctor.map (nerveMap f.monotone.functor) ≫ (nerveOpIso Q).inv =
      (nerveOpIso P).inv ≫ nerveMap f.monotone.functor.op := by
    rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  calc SSet.opFunctor.map (nerveMap f.monotone.functor) ≫ (nerveOpOrderDualIso Q).hom
      = (SSet.opFunctor.map (nerveMap f.monotone.functor) ≫ (nerveOpIso Q).inv) ≫
          nerveMap (opToDualEquiv Q).functor := by
        simp only [nerveOpOrderDualIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (nerveOpIso P).inv ≫ nerveMap f.monotone.functor.op ≫
          nerveMap (opToDualEquiv Q).functor := by rw [h1, Category.assoc]
    _ = (nerveOpOrderDualIso P).hom ≫ nerveMap f.dual.monotone.functor := rfl

private theorem yonedaEquiv_opEdgeMap_local {A : SSet.{0}} (e : (Δ[1] : SSet.{0}) ⟶ A) :
    SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap e) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [LeanFormalizations.Quasicategories.opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map,
    Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_app]
  have h : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{0} ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

/-- An arrow `a ≤ b` in a poset `P` gives a coCartesian edge of `nerveMap f` iff `b` is least
among elements above `a` whose image is at least `f b`. -/
private theorem isCocartesianEdge_nerveMap_orderHom_iff {P Q : Type 0}
    [PartialOrder P] [PartialOrder Q] (f : P →o Q) {a b : P} (hab : a ≤ b) :
    IsCocartesianEdge (nerveMap f.monotone.functor)
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE hab))) ↔
      ∀ x : P, a ≤ x → f b ≤ f x → b ≤ x := by
  let e : (Δ[1] : SSet.{0}) ⟶ nerve P := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE hab))
  have hPb : IsPullback (nerveOpOrderDualIso P).hom (SSet.opFunctor.map (nerveMap f.monotone.functor))
      (nerveMap f.dual.monotone.functor) (nerveOpOrderDualIso Q).hom :=
    IsPullback.of_horiz_isIso ⟨(nerveOpOrderDualIso_natural f).symm⟩
  have hEdge : LeanFormalizations.Quasicategories.opEdgeMap e ≫ (nerveOpOrderDualIso P).hom =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (homOfLE (OrderDual.toDual_le_toDual.2 hab) :
          (OrderDual.toDual b : Pᵒᵈ) ⟶ OrderDual.toDual a) : (nerve Pᵒᵈ).obj (op ⦋1⦌)) := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_opEdgeMap_local]
    dsimp only [e, nerveOpOrderDualIso, Iso.trans_hom, Iso.symm_hom]
    refine (congrArg (((nerveOpIso P).inv ≫ nerveMap (opToDualEquiv P).functor).app (op ⦋1⦌))
      (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply SSet.yonedaEquiv _))).trans ?_
    change (nerveMap (opToDualEquiv P).functor).app (op ⦋1⦌)
      ((nerveOpIso P).inv.app (op ⦋1⦌) (SSet.opObjEquiv.symm (ComposableArrows.mk₁ (homOfLE hab)))) = _
    rw [nerveOpIso_inv_app]
    exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  change IsCartesianEdge (SSet.opFunctor.map (nerveMap f.monotone.functor))
      (LeanFormalizations.Quasicategories.opEdgeMap e) ↔ _
  have hIff : IsCartesianEdge (SSet.opFunctor.map (nerveMap f.monotone.functor))
        (LeanFormalizations.Quasicategories.opEdgeMap e) ↔
      IsCartesianEdge (nerveMap f.dual.monotone.functor)
        (LeanFormalizations.Quasicategories.opEdgeMap e ≫ (nerveOpOrderDualIso P).hom) := by
    constructor
    · intro hc
      have hPbInv : IsPullback (nerveOpOrderDualIso P).inv (nerveMap f.dual.monotone.functor)
          (SSet.opFunctor.map (nerveMap f.monotone.functor)) (nerveOpOrderDualIso Q).inv :=
        IsPullback.of_horiz_isIso ⟨by
          rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
          exact nerveOpOrderDualIso_natural f⟩
      exact isCartesianEdge_of_isPullback hPbInv _ (by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]; exact hc)
    · intro hc
      exact isCartesianEdge_of_isPullback hPb _ hc
  rw [hIff, hEdge, isCartesianEdge_nerveMap_iff_isStronglyCartesian,
    isStronglyCartesian_orderHom_iff f.dual]
  rfl

private theorem isBicartesianFibration_movingProjection :
    IsBicartesianFibration movingProjection := by
  have hCart : IsCartesianFibration movingProjection := by
    apply (isCartesianFibration_nerveMap_iff_isFibered _).2
    apply isFibered_orderHom_of_exists_greatest
    intro b k hk
    by_cases hEq : k = movingProjOrder b
    · exact ⟨b, le_rfl, hEq.symm, fun _ hx _ ↦ hx⟩
    · cases b with
      | inl s =>
        exfalso; apply hEq; fin_cases k
        · rfl
        · exact absurd (show (1 : Fin 2) ≤ 0 from hk) (by decide)
      | inr t =>
        have hk0 : k = 0 := by fin_cases k <;> first | rfl | exact absurd rfl hEq
        subst hk0
        refine ⟨.inl (movingR t), (movingGalois (movingR t) t).2 le_rfl, rfl, ?_⟩
        intro x hxb hx0
        cases x with
        | inl s => exact (movingGalois s t).1 hxb
        | inr t' => exact absurd (show (1 : Fin 2) ≤ 0 from hx0) (by decide)
  have hCocart : IsCocartesianFibration movingProjection := by
    change IsCartesianFibration (SSet.opFunctor.map movingProjection)
    have hFibDual : movingProjOrder.dual.monotone.functor.IsFibered := by
      apply isFibered_orderHom_of_exists_greatest
      intro b k hk
      by_cases hEq : k = movingProjOrder.dual b
      · exact ⟨b, le_rfl, hEq.symm, fun _ hx _ ↦ hx⟩
      · cases b with
        | inr t =>
          exfalso; apply hEq
          change (movingProjOrder (.inr t) : Fin 2) ≤ OrderDual.ofDual k at hk
          have hk' : OrderDual.ofDual k = 1 := by
            generalize OrderDual.ofDual k = k' at hk ⊢
            fin_cases k'
            · exact absurd (show (1 : Fin 2) ≤ 0 from hk) (by decide)
            · rfl
          exact congrArg OrderDual.toDual hk'
        | inl s =>
          have hk1 : k = OrderDual.toDual (1 : Fin 2) := by
            have hk' : OrderDual.ofDual k ≠ 0 := fun h0 ↦ hEq (congrArg OrderDual.toDual h0)
            have h1 : OrderDual.ofDual k = 1 := by
              generalize OrderDual.ofDual k = k' at hk' ⊢
              fin_cases k'
              · exact absurd rfl hk'
              · rfl
            exact congrArg OrderDual.toDual h1
          subst hk1
          refine ⟨OrderDual.toDual (.inr (movingL s)),
            show totalELe (.inl s) (.inr (movingL s)) from le_rfl, rfl, ?_⟩
          intro x hxb hx1
          cases x with
          | inl s' => exact absurd (show (1 : Fin 2) ≤ 0 from hx1) (by decide)
          | inr t => exact hxb
    have hEq : SSet.opFunctor.map movingProjection =
        (nerveOpOrderDualIso TotalE).hom ≫
          nerveMap movingProjOrder.dual.monotone.functor ≫
          (nerveOpOrderDualIso (Fin 2)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact nerveOpOrderDualIso_natural movingProjOrder
    rw [hEq]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp ((isCartesianFibration_nerveMap_iff_isFibered _).2 hFibDual)
        (isCartesianFibration_of_isIso _))
  exact ⟨hCart, hCocart⟩

private theorem movingBaseEdge_endpoint_zero :
    edgeEndpointPoint movingBaseEdge 0 = posetNerveVertex (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₀ rfl

private theorem movingBaseEdge_endpoint_one :
    edgeEndpointPoint movingBaseEdge 1 = posetNerveVertex (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₀ rfl

/-- Strict fiber of `movingProjection` over `0` is isomorphic to `nerve PosetA`. -/
private def movingFiberZeroIso :
    pullback movingProjection (edgeEndpointPoint movingBaseEdge 0) ≅ nerve PosetA := by
  let eFib : OrderHomFiber movingProjOrder 0 ≃o PosetA :=
    { toFun := fun x ↦ match x with
        | ⟨.inl s, _⟩ => s
        | ⟨.inr _, hx⟩ => False.elim ((by decide : (1 : Fin 2) ≠ 0) hx)
      invFun := fun s ↦ ⟨.inl s, rfl⟩
      left_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl s => rfl
        | inr _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hx)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        cases x with
        | inr _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hx)
        | inl s =>
          cases y with
          | inr _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hy)
          | inl s' => rfl }
  have hPb0 := posetNerveFiber_isPullback movingProjOrder 0
  let eNerve : nerve (OrderHomFiber movingProjOrder 0) ≅ nerve PosetA :=
    { hom := nerveMap (OrderHom.mk eFib eFib.monotone).monotone.functor
      inv := nerveMap (OrderHom.mk eFib.symm eFib.symm.monotone).monotone.functor
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ eFib.left_inv (x.obj i)) (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ eFib.right_inv (x.obj i)) (fun _ _ ↦ Subsingleton.elim _ _) }
  exact eqToIso (congrArg (fun t ↦ pullback movingProjection t) movingBaseEdge_endpoint_zero) ≪≫
    hPb0.isoPullback.symm ≪≫ eNerve

/-- Strict fiber of `movingProjection` over `1` is isomorphic to `nerve PosetB`. -/
private def movingFiberOneIso :
    pullback movingProjection (edgeEndpointPoint movingBaseEdge 1) ≅ nerve PosetB := by
  let eFib : OrderHomFiber movingProjOrder 1 ≃o PosetB :=
    { toFun := fun x ↦ match x with
        | ⟨.inr t, _⟩ => t
        | ⟨.inl _, hx⟩ => False.elim ((by decide : (0 : Fin 2) ≠ 1) hx)
      invFun := fun t ↦ ⟨.inr t, rfl⟩
      left_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩
        cases x with
        | inr t => rfl
        | inl _ => exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hx)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        cases x with
        | inl _ => exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hx)
        | inr t =>
          cases y with
          | inl _ => exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hy)
          | inr t' => rfl }
  have hPb1 := posetNerveFiber_isPullback movingProjOrder 1
  let eNerve : nerve (OrderHomFiber movingProjOrder 1) ≅ nerve PosetB :=
    { hom := nerveMap (OrderHom.mk eFib eFib.monotone).monotone.functor
      inv := nerveMap (OrderHom.mk eFib.symm eFib.symm.monotone).monotone.functor
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ eFib.left_inv (x.obj i)) (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ComposableArrows.ext (fun i ↦ eFib.right_inv (x.obj i)) (fun _ _ ↦ Subsingleton.elim _ _) }
  exact eqToIso (congrArg (fun t ↦ pullback movingProjection t) movingBaseEdge_endpoint_one) ≪≫
    hPb1.isoPullback.symm ≪≫ eNerve

private theorem movingFiberZeroIso_inv_fst :
    movingFiberZeroIso.inv ≫ pullback.fst movingProjection (edgeEndpointPoint movingBaseEdge 0) =
      nerveMap (OrderHom.mk TotalE.inl (fun _ _ h ↦ h) : PosetA →o TotalE).monotone.functor := by
  unfold movingFiberZeroIso
  simp only [Iso.trans_inv, Category.assoc, Iso.symm_inv]
  have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)} (h : t₁ = t₂),
      (eqToIso (congrArg (fun t ↦ pullback movingProjection t) h)).inv ≫
        pullback.fst movingProjection t₁ = pullback.fst movingProjection t₂ := by
    rintro _ _ rfl; exact Category.id_comp _
  rw [hEq movingBaseEdge_endpoint_zero, IsPullback.isoPullback_hom_fst]
  rfl

private theorem movingFiberOneIso_inv_fst :
    movingFiberOneIso.inv ≫ pullback.fst movingProjection (edgeEndpointPoint movingBaseEdge 1) =
      nerveMap (OrderHom.mk TotalE.inr (fun _ _ h ↦ h) : PosetB →o TotalE).monotone.functor := by
  unfold movingFiberOneIso
  simp only [Iso.trans_inv, Category.assoc, Iso.symm_inv]
  have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)} (h : t₁ = t₂),
      (eqToIso (congrArg (fun t ↦ pullback movingProjection t) h)).inv ≫
        pullback.fst movingProjection t₁ = pullback.fst movingProjection t₂ := by
    rintro _ _ rfl; exact Category.id_comp _
  rw [hEq movingBaseEdge_endpoint_one, IsPullback.isoPullback_hom_fst]
  rfl

/-- Functor out of the product category `P × Q` (with `uniformProd`) induced by a monotone map
`P × Q →o R`. -/
private def prodOrderHomFunctor {P Q R : Type 0} [PartialOrder P] [PartialOrder Q]
    [PartialOrder R] (f : P × Q →o R) : (P × Q) ⥤ R where
  obj x := f x
  map h := homOfLE (f.monotone ⟨leOfHom h.1, leOfHom h.2⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Explicit monotone left cylinder `H_L : PosetA × Fin 2 →o TotalE`. -/
private def movingCylL : PosetA × Fin 2 →o TotalE where
  toFun := fun p ↦ match p with
    | (s, 0) => .inl s
    | (s, 1) => .inr (movingL s)
  monotone' x y h := by
    rcases x with ⟨s, i⟩; rcases y with ⟨s', j⟩
    fin_cases i <;> fin_cases j
    · exact h.1
    · exact movingL.monotone h.1
    · exact absurd (show (1 : Fin 2) ≤ 0 from h.2) (by decide)
    · exact movingL.monotone h.1

/-- Explicit monotone right cylinder `H_R : PosetB × Fin 2 →o TotalE`. -/
private def movingCylR : PosetB × Fin 2 →o TotalE where
  toFun := fun p ↦ match p with
    | (t, 0) => .inl (movingR t)
    | (t, 1) => .inr t
  monotone' x y h := by
    rcases x with ⟨t, i⟩; rcases y with ⟨t', j⟩
    fin_cases i <;> fin_cases j
    · exact movingR.monotone h.1
    · exact (movingGalois (movingR t) t').2 (movingR.monotone h.1)
    · exact absurd (show (1 : Fin 2) ≤ 0 from h.2) (by decide)
    · exact h.1

private theorem totalE_le_movingL (s : PosetA) : (TotalE.inl s : TotalE) ≤ .inr (movingL s) := by
  change movingL s ≤ movingL s; exact le_rfl

private theorem totalE_le_movingR (t : PosetB) : (TotalE.inl (movingR t) : TotalE) ≤ .inr t :=
  (movingGalois (movingR t) t).2 le_rfl

private theorem nerveProdComparison_obj {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    (d : SimplexCategoryᵒᵖ) (x : (nerve P ⊗ nerve Q).obj d) (j : Fin (d.unop.len + 1)) :
    ((nerveProdComparison P Q).app d x).obj j = (x.1.obj j, x.2.obj j) := by
  rw [nerveProdComparison_app]; rfl

private theorem yonedaEquiv_lift_fst {X Y : SSet.{0}} (f : (Δ[1] : SSet.{0}) ⟶ X)
    (g : (Δ[1] : SSet.{0}) ⟶ Y) :
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f g)).1 = SSet.yonedaEquiv f := by
  have := congrArg SSet.yonedaEquiv (CartesianMonoidalCategory.lift_fst f g)
  rwa [SSet.yonedaEquiv_comp] at this

private theorem yonedaEquiv_lift_snd {X Y : SSet.{0}} (f : (Δ[1] : SSet.{0}) ⟶ X)
    (g : (Δ[1] : SSet.{0}) ⟶ Y) :
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f g)).2 = SSet.yonedaEquiv g := by
  have := congrArg SSet.yonedaEquiv (CartesianMonoidalCategory.lift_snd f g)
  rwa [SSet.yonedaEquiv_comp] at this

/-- `nerveMap movingL` is literally associated on the left to `movingProjection` along
`movingBaseEdge` (witnessed by the explicit cylinder `movingCylL`). -/
private theorem isAssociatedLeft_movingL :
    (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).IsAssociatedLeft
      (movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) := by
  let e1 : (Δ[1] : SSet.{0}) ≅ nerve (Fin 2) := deltaOneIsoNerveFin2
  have hEdgeIso : movingBaseEdge = e1.hom := movingBaseEdge_eq_iso
  have : IsIso movingBaseEdge := hEdgeIso ▸ inferInstance
  let pbEdgeSq : IsPullback (𝟙 (nerve TotalE)) (movingProjection ≫ e1.inv)
      movingProjection movingBaseEdge :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hEdgeIso, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  let pbEdge : nerve TotalE ≅ pullback movingProjection movingBaseEdge := pbEdgeSq.isoPullback
  let H : pullback movingProjection
        (SSet.const (movingBaseEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ⊗ (Δ[1] : SSet.{0}) ⟶
      pullback movingProjection movingBaseEdge :=
    (movingFiberZeroIso.hom ⊗ₘ e1.hom) ≫ nerveProdComparison PosetA (Fin 2) ≫
      nerveMap (prodOrderHomFunctor movingCylL) ≫ pbEdge.hom
  have hCylProj : nerveProdComparison PosetA (Fin 2) ≫
      nerveMap (prodOrderHomFunctor movingCylL) ≫ movingProjection =
      snd (nerve PosetA) (nerve (Fin 2)) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change movingProjOrder (movingCylL (((nerveProdComparison PosetA (Fin 2)).app d x).obj j)) = x.2.obj j
    rw [nerveProdComparison_obj]
    generalize x.2.obj j = k
    fin_cases k <;> rfl
  refine ⟨⟨H, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · -- Over `Δ[1]`
    dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
    simp only [Category.assoc, pbEdgeSq.isoPullback_hom_snd]
    rw [← Category.assoc (nerveMap (prodOrderHomFunctor movingCylL)),
      ← Category.assoc (nerveProdComparison PosetA (Fin 2)), hCylProj]
    simp only [tensorHom_snd_assoc, Iso.hom_inv_id, Category.comp_id]
  · -- At source `0`
    apply pullback.hom_ext
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).sourceInclusion ≫
          pullback.fst movingProjection movingBaseEdge =
          pullback.fst movingProjection (edgeEndpointPoint movingBaseEdge 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 0).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _) ≫
          pullback.fst movingProjection movingBaseEdge = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      refine Eq.trans ?_ hIncl.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_fst, Category.comp_id]
      apply (cancel_epi movingFiberZeroIso.inv).1
      refine Eq.trans ?_ movingFiberZeroIso_inv_fst.symm
      have hStep : movingFiberZeroIso.inv ≫
          IntervalCorrespondence.intervalFace
            (pullback movingProjection
              (SSet.const (movingBaseEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) 0 ≫
          (movingFiberZeroIso.hom ⊗ₘ e1.hom) ≫ nerveProdComparison PosetA (Fin 2) ≫
          nerveMap (prodOrderHomFunctor movingCylL) =
          CartesianMonoidalCategory.lift (𝟙 (nerve PosetA))
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ e1.hom) ≫
            nerveProdComparison PosetA (Fin 2) ≫ nerveMap (prodOrderHomFunctor movingCylL) := by
        simp only [← Category.assoc]
        exact congrArg (fun u ↦ (u ≫ nerveProdComparison PosetA (Fin 2)) ≫
          nerveMap (prodOrderHomFunctor movingCylL)) (by
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalFace]
          · simp [IntervalCorrespondence.intervalFace, SSet.comp_const])
      refine hStep.trans ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      change movingCylL (((nerveProdComparison PosetA (Fin 2)).app d _).obj i) = TotalE.inl (a.obj i)
      rw [nerveProdComparison_obj]
      rfl
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).sourceInclusion ≫
          pullback.snd movingProjection movingBaseEdge =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 0).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _ ≫
          pullback.snd movingProjection movingBaseEdge = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      refine Eq.trans ?_ hIncl.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_snd]
      rw [← Category.assoc (nerveMap (prodOrderHomFunctor movingCylL)),
        ← Category.assoc (nerveProdComparison PosetA (Fin 2)), hCylProj]
      simp only [tensorHom_snd_assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
  · -- At target `1`
    apply pullback.hom_ext
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).targetInclusion ≫
          pullback.fst movingProjection movingBaseEdge =
          pullback.fst movingProjection (edgeEndpointPoint movingBaseEdge 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 1).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _) ≫
          pullback.fst movingProjection movingBaseEdge = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have hRhs : ((movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) ≫
          (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).targetInclusion) ≫
          pullback.fst movingProjection movingBaseEdge =
          movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫
            nerveMap (OrderHom.mk TotalE.inr (fun _ _ h ↦ h) : PosetB →o TotalE).monotone.functor := by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hIncl).trans ?_)
        rw [Category.assoc, Category.assoc, movingFiberOneIso_inv_fst]
      refine Eq.trans ?_ hRhs.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_fst, Category.comp_id]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      change movingCylL (((nerveProdComparison PosetA (Fin 2)).app d _).obj i) =
        TotalE.inr (movingL ((movingFiberZeroIso.hom.app d a).obj i))
      rw [nerveProdComparison_obj]; rfl
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).targetInclusion ≫
          pullback.snd movingProjection movingBaseEdge =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 1).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _ ≫
          pullback.snd movingProjection movingBaseEdge = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      have hRhs : ((movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) ≫
          (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).targetInclusion) ≫
          pullback.snd movingProjection movingBaseEdge =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hIncl).trans (SSet.comp_const _ _))
      refine Eq.trans ?_ hRhs.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_snd]
      rw [← Category.assoc (nerveMap (prodOrderHomFunctor movingCylL)),
        ← Category.assoc (nerveProdComparison PosetA (Fin 2)), hCylProj]
      simp only [tensorHom_snd_assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
  · -- Each vertical edge `intervalEdge x ≫ H` is coCartesian
    let s : PosetA := (movingFiberZeroIso.hom.app (op ⦋0⦌) x).obj 0
    apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback movingProjection movingBaseEdge)
    have hEdgeEq : (IntervalCorrespondence.intervalEdge x ≫ H) ≫
          pullback.fst movingProjection movingBaseEdge =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (totalE_le_movingL s)) :
          (nerve TotalE).obj (op ⦋1⦌)) := by
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_fst, Category.comp_id]
      have hLift : IntervalCorrespondence.intervalEdge x ≫ (movingFiberZeroIso.hom ⊗ₘ e1.hom) =
          CartesianMonoidalCategory.lift (SSet.const (movingFiberZeroIso.hom.app (op ⦋0⦌) x)) e1.hom := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc (IntervalCorrespondence.intervalEdge x), hLift]
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
      rw [← Category.assoc (CartesianMonoidalCategory.lift _ _),
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      change movingCylL (((nerveProdComparison PosetA (Fin 2)).app (op ⦋1⦌) _).obj i) = _
      rw [nerveProdComparison_obj, yonedaEquiv_lift_fst, yonedaEquiv_lift_snd, ← hEdgeIso]
      have h2 : (SSet.yonedaEquiv movingBaseEdge).obj i =
          (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))).obj i :=
        congrArg (fun c : ComposableArrows (Fin 2) 1 ↦ c.obj i) yonedaEquiv_movingBaseEdge
      rw [h2]
      fin_cases i <;> rfl
    exact hEdgeEq.symm ▸ (isCocartesianEdge_nerveMap_orderHom_iff movingProjOrder (totalE_le_movingL s)).2 (by
      intro y hy hy1
      cases y with
      | inl s' => exact absurd (show (1 : Fin 2) ≤ 0 from hy1) (by decide)
      | inr t => exact hy)

/-- `nerveMap movingR` is literally associated on the right to `movingProjection` along
`movingBaseEdge` (witnessed by the explicit cylinder `movingCylR`). -/
private theorem isAssociatedRight_movingR :
    (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).IsAssociatedRight
      (movingFiberOneIso.hom ≫ nerveMap movingR.monotone.functor ≫ movingFiberZeroIso.inv) := by
  let e1 : (Δ[1] : SSet.{0}) ≅ nerve (Fin 2) := deltaOneIsoNerveFin2
  have hEdgeIso : movingBaseEdge = e1.hom := movingBaseEdge_eq_iso
  have : IsIso movingBaseEdge := hEdgeIso ▸ inferInstance
  let pbEdgeSq : IsPullback (𝟙 (nerve TotalE)) (movingProjection ≫ e1.inv)
      movingProjection movingBaseEdge :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hEdgeIso, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  let pbEdge : nerve TotalE ≅ pullback movingProjection movingBaseEdge := pbEdgeSq.isoPullback
  let H : pullback movingProjection
        (SSet.const (movingBaseEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ⊗ (Δ[1] : SSet.{0}) ⟶
      pullback movingProjection movingBaseEdge :=
    (movingFiberOneIso.hom ⊗ₘ e1.hom) ≫ nerveProdComparison PosetB (Fin 2) ≫
      nerveMap (prodOrderHomFunctor movingCylR) ≫ pbEdge.hom
  have hCylProj : nerveProdComparison PosetB (Fin 2) ≫
      nerveMap (prodOrderHomFunctor movingCylR) ≫ movingProjection =
      snd (nerve PosetB) (nerve (Fin 2)) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change movingProjOrder (movingCylR (((nerveProdComparison PosetB (Fin 2)).app d x).obj j)) = x.2.obj j
    rw [nerveProdComparison_obj]
    generalize x.2.obj j = idx
    fin_cases idx <;> rfl
  refine ⟨⟨H, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
  · dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
    simp only [Category.assoc, pbEdgeSq.isoPullback_hom_snd]
    rw [← Category.assoc (nerveMap (prodOrderHomFunctor movingCylR)),
      ← Category.assoc (nerveProdComparison PosetB (Fin 2)), hCylProj]
    simp only [tensorHom_snd_assoc, Iso.hom_inv_id, Category.comp_id]
  · apply pullback.hom_ext
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).sourceInclusion ≫
          pullback.fst movingProjection movingBaseEdge =
          pullback.fst movingProjection (edgeEndpointPoint movingBaseEdge 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 0).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _) ≫
          pullback.fst movingProjection movingBaseEdge = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have hRhs : ((movingFiberOneIso.hom ≫ nerveMap movingR.monotone.functor ≫ movingFiberZeroIso.inv) ≫
          (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).sourceInclusion) ≫
          pullback.fst movingProjection movingBaseEdge =
          movingFiberOneIso.hom ≫ nerveMap movingR.monotone.functor ≫
            nerveMap (OrderHom.mk TotalE.inl (fun _ _ h ↦ h) : PosetA →o TotalE).monotone.functor := by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hIncl).trans ?_)
        rw [Category.assoc, Category.assoc, movingFiberZeroIso_inv_fst]
      refine Eq.trans ?_ hRhs.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_fst, Category.comp_id]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      change movingCylR (((nerveProdComparison PosetB (Fin 2)).app d _).obj i) =
        TotalE.inl (movingR ((movingFiberOneIso.hom.app d b).obj i))
      rw [nerveProdComparison_obj]; rfl
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).sourceInclusion ≫
          pullback.snd movingProjection movingBaseEdge =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 0).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _ ≫
          pullback.snd movingProjection movingBaseEdge = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      have hRhs : ((movingFiberOneIso.hom ≫ nerveMap movingR.monotone.functor ≫ movingFiberZeroIso.inv) ≫
          (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).sourceInclusion) ≫
          pullback.snd movingProjection movingBaseEdge =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hIncl).trans (SSet.comp_const _ _))
      refine Eq.trans ?_ hRhs.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_snd]
      rw [← Category.assoc (nerveMap (prodOrderHomFunctor movingCylR)),
        ← Category.assoc (nerveProdComparison PosetB (Fin 2)), hCylProj]
      simp only [tensorHom_snd_assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
  · apply pullback.hom_ext
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).targetInclusion ≫
          pullback.fst movingProjection movingBaseEdge =
          pullback.fst movingProjection (edgeEndpointPoint movingBaseEdge 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 1).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _) ≫
          pullback.fst movingProjection movingBaseEdge = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      refine Eq.trans ?_ hIncl.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_fst, Category.comp_id]
      apply (cancel_epi movingFiberOneIso.inv).1
      refine Eq.trans ?_ movingFiberOneIso_inv_fst.symm
      have hStep : movingFiberOneIso.inv ≫
          IntervalCorrespondence.intervalFace
            (pullback movingProjection
              (SSet.const (movingBaseEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) 1 ≫
          (movingFiberOneIso.hom ⊗ₘ e1.hom) ≫ nerveProdComparison PosetB (Fin 2) ≫
          nerveMap (prodOrderHomFunctor movingCylR) =
          CartesianMonoidalCategory.lift (𝟙 (nerve PosetB))
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e1.hom) ≫
            nerveProdComparison PosetB (Fin 2) ≫ nerveMap (prodOrderHomFunctor movingCylR) := by
        simp only [← Category.assoc]
        exact congrArg (fun u ↦ (u ≫ nerveProdComparison PosetB (Fin 2)) ≫
          nerveMap (prodOrderHomFunctor movingCylR)) (by
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalFace]
          · simp [IntervalCorrespondence.intervalFace, SSet.comp_const])
      refine hStep.trans ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro b
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      change movingCylR (((nerveProdComparison PosetB (Fin 2)).app d _).obj i) = TotalE.inr (b.obj i)
      rw [nerveProdComparison_obj]
      rfl
    · have hIncl : (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).targetInclusion ≫
          pullback.snd movingProjection movingBaseEdge =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso movingProjection movingBaseEdge 1).inv ≫
          pullback.fst (pullback.snd movingProjection movingBaseEdge) _ ≫
          pullback.snd movingProjection movingBaseEdge = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      refine Eq.trans ?_ hIncl.symm
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_snd]
      rw [← Category.assoc (nerveMap (prodOrderHomFunctor movingCylR)),
        ← Category.assoc (nerveProdComparison PosetB (Fin 2)), hCylProj]
      simp only [tensorHom_snd_assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
  · let t : PosetB := (movingFiberOneIso.hom.app (op ⦋0⦌) y).obj 0
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback movingProjection movingBaseEdge)
    have hEdgeEq : (IntervalCorrespondence.intervalEdge y ≫ H) ≫
          pullback.fst movingProjection movingBaseEdge =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (totalE_le_movingR t)) :
          (nerve TotalE).obj (op ⦋1⦌)) := by
      dsimp only [H, pbEdge, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pbEdgeSq.isoPullback_hom_fst, Category.comp_id]
      have hLift : IntervalCorrespondence.intervalEdge y ≫ (movingFiberOneIso.hom ⊗ₘ e1.hom) =
          CartesianMonoidalCategory.lift (SSet.const (movingFiberOneIso.hom.app (op ⦋0⦌) y)) e1.hom := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc (IntervalCorrespondence.intervalEdge y), hLift]
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
      rw [← Category.assoc (CartesianMonoidalCategory.lift _ _),
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      change movingCylR (((nerveProdComparison PosetB (Fin 2)).app (op ⦋1⦌) _).obj i) = _
      rw [nerveProdComparison_obj, yonedaEquiv_lift_fst, yonedaEquiv_lift_snd, ← hEdgeIso]
      have h2 : (SSet.yonedaEquiv movingBaseEdge).obj i =
          (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))).obj i :=
        congrArg (fun c : ComposableArrows (Fin 2) 1 ↦ c.obj i) yonedaEquiv_movingBaseEdge
      rw [h2]
      fin_cases i <;> rfl
    exact hEdgeEq.symm ▸ (isCartesianEdge_nerveMap_iff_isStronglyCartesian _ _).2
      ((isStronglyCartesian_orderHom_iff movingProjOrder _).2 (by
        intro x hxt hx0
        cases x with
        | inl s => exact (movingGalois s t).1 hxt
        | inr t' => exact absurd (show (1 : Fin 2) ≤ 0 from hx0) (by decide)))

private theorem posetB_le_of_hom {x y : (nerve PosetB).HomotopyCategory} (f : x ⟶ y) :
    nerveEquiv (HomotopyCategory.objEquiv x) ≤ nerveEquiv (HomotopyCategory.objEquiv y) := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e =>
    rename_i u v
    have h0 : nerveEquiv u = e.edge.obj 0 := congrArg nerveEquiv e.src_eq.symm
    have h1 : nerveEquiv v = e.edge.obj 1 := congrArg nerveEquiv e.tgt_eq.symm
    change nerveEquiv u ≤ nerveEquiv v
    rw [h0, h1]
    exact leOfHom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  | comp _ _ h1 h2 => exact h1.trans h2

private theorem posetBOp_le_of_hom {x y : (nerve PosetB).op.HomotopyCategory} (f : x ⟶ y) :
    nerveEquiv (SSet.opObjEquiv (HomotopyCategory.objEquiv y)) ≤
      nerveEquiv (SSet.opObjEquiv (HomotopyCategory.objEquiv x)) := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e =>
    rename_i u v
    let s : ComposableArrows PosetB 1 := SSet.opObjEquiv e.edge
    have h1 : nerveEquiv (SSet.opObjEquiv u) = s.obj 1 := by
      have hs := congrArg (fun a ↦ nerveEquiv (SSet.opObjEquiv a)) e.src_eq
      exact hs.symm.trans (congrArg nerveEquiv (δ_opObjEquiv (X := nerve PosetB) (0 : Fin 2) e.edge)).symm
    have h0 : nerveEquiv (SSet.opObjEquiv v) = s.obj 0 := by
      have ht := congrArg (fun a ↦ nerveEquiv (SSet.opObjEquiv a)) e.tgt_eq
      exact ht.symm.trans (congrArg nerveEquiv (δ_opObjEquiv (X := nerve PosetB) (1 : Fin 2) e.edge)).symm
    change nerveEquiv (SSet.opObjEquiv v) ≤ nerveEquiv (SSet.opObjEquiv u)
    rw [h0, h1]
    exact leOfHom (s.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  | comp _ _ h1 h2 => exact h2.trans h1

/-- `nerve PosetB` is not self-dual: `PosetB` has an initial object (`t₀`) and no terminal object,
whereas `(nerve PosetB)ᵒᵖ` has a terminal object and no initial object. -/
private theorem not_categoricalEquivalences_posetB_op_to_self
    (w : (nerve PosetB).op ⟶ nerve PosetB) : ¬ SSet.categoricalEquivalences w := by
  intro hw
  let : (nerve PosetB).op.Quasicategory := quasicategory_op
  have hEq : (mapHomotopyCategory w).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hw
  let H := mapHomotopyCategory w
  let x := H.objPreimage (HomotopyCategory.mk (nerveEquiv.symm PosetB.t0))
  have key (p : PosetB) : p ≤ nerveEquiv (SSet.opObjEquiv (HomotopyCategory.objEquiv x)) := by
    let z₀ : (nerve PosetB).obj (op ⦋0⦌) := nerveEquiv.symm p
    let z : (nerve PosetB).op.HomotopyCategory :=
      HomotopyCategory.mk ((SSet.opObjEquiv (X := nerve PosetB)).symm z₀)
    let q : PosetB := nerveEquiv (HomotopyCategory.objEquiv (H.obj z))
    have ht0 : PosetB.t0 ≤ q := by cases q <;> decide
    have hTgt : (nerve PosetB).δ 0 (ComposableArrows.mk₁ (homOfLE ht0)) =
        HomotopyCategory.objEquiv (H.obj z) :=
      (ComposableArrows.ext₀ rfl : (nerve PosetB).δ 0 (ComposableArrows.mk₁ (homOfLE ht0)) =
        nerveEquiv.symm q).trans (nerveEquiv.symm_apply_apply _)
    let e : (nerve PosetB).Edge (nerveEquiv.symm PosetB.t0) (HomotopyCategory.objEquiv (H.obj z)) :=
      Edge.mk (ComposableArrows.mk₁ (homOfLE ht0)) (ComposableArrows.ext₀ rfl) hTgt
    have hHom : H.obj x ⟶ H.obj z :=
      (H.objObjPreimageIso _).hom ≫ HomotopyCategory.homMk e
    have hLe := posetBOp_le_of_hom (H.preimage hHom)
    change nerveEquiv (SSet.opObjEquiv ((SSet.opObjEquiv (X := nerve PosetB)).symm z₀)) ≤ _ at hLe
    rw [Equiv.apply_symm_apply] at hLe
    exact (Equiv.apply_symm_apply nerveEquiv p).symm.trans_le hLe
  have hNoTop : ∀ q : PosetB, ¬ ∀ p : PosetB, p ≤ q := by
    intro q hq
    cases q
    · exact (by decide : ¬ PosetB.ta ≤ PosetB.t0) (hq .ta)
    · exact (by decide : ¬ PosetB.tb ≤ PosetB.ta) (hq .tb)
    · exact (by decide : ¬ PosetB.ta ≤ PosetB.tb) (hq .ta)
  exact hNoTop _ key

/-- `nerveMap movingL` is not a categorical equivalence (`t_b` is not isomorphic to `L(s₀) = t₀`
or `L(s₁) = tₐ` in `PosetB`). -/
private theorem not_categoricalEquivalences_movingL :
    ¬ SSet.categoricalEquivalences (nerveMap movingL.monotone.functor) := by
  intro hf
  have hEq : (mapHomotopyCategory (nerveMap movingL.monotone.functor)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  obtain ⟨a, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (nerveMap movingL.monotone.functor))
    (HomotopyCategory.mk (nerveEquiv.symm PosetB.tb))
  have h1 : movingL (nerveEquiv (HomotopyCategory.objEquiv a)) ≤ PosetB.tb :=
    posetB_le_of_hom iso.hom
  have h2 : PosetB.tb ≤ movingL (nerveEquiv (HomotopyCategory.objEquiv a)) :=
    posetB_le_of_hom iso.inv
  have heq : movingL (nerveEquiv (HomotopyCategory.objEquiv a)) = PosetB.tb :=
    le_antisymm h1 h2
  generalize nerveEquiv (HomotopyCategory.objEquiv a) = s at heq
  cases s <;> cases heq

/-- Strict simplicial diagram `F : Fin 2 ⥤ SSet.{0}` with `F(0) = N(A)`, `F(1) = N(B)`, and
`F(0 ≤ 1) = N(L)`. -/
private def movingDiagram : Fin 2 ⥤ SSet.{0} where
  obj := fun i ↦ match i with
    | 0 => nerve PosetA
    | 1 => nerve PosetB
  map {i j} f :=
    match i, j with
    | 0, 0 => 𝟙 (nerve PosetA)
    | 1, 1 => 𝟙 (nerve PosetB)
    | 0, 1 => nerveMap movingL.monotone.functor
    | 1, 0 => False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f))
  map_id i := by fin_cases i <;> rfl
  map_comp {i j k} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom g))
    · exact (Category.comp_id _).symm
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f))
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f))
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom g))
    · exact (Category.id_comp _).symm

private theorem movingDiagram_quasicategory (i : Fin 2) : (movingDiagram.obj i).Quasicategory := by
  fin_cases i
  · exact (inferInstance : (nerve PosetA).Quasicategory)
  · exact (inferInstance : (nerve PosetB).Quasicategory)

/-- Extract the `PosetA` value of a `TotalE` element known to project to `0`. -/
private def totalEAsA (x : TotalE) (hx : movingProjOrder x = 0) : PosetA :=
  match x, hx with
  | .inl s, _ => s
  | .inr _, hx => False.elim ((by decide : (1 : Fin 2) ≠ 0) hx)

private theorem totalEAsA_mono {x y : TotalE} (hx : movingProjOrder x = 0)
    (hy : movingProjOrder y = 0) (hxy : x ≤ y) :
    totalEAsA x hx ≤ totalEAsA y hy := by
  cases x with
  | inr _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hx)
  | inl s₁ =>
    cases y with
    | inr _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hy)
    | inl s₂ => exact hxy

/-- Value map `Δ[j.val] ⟶ movingDiagram.obj (movingProjOrder (x.obj j))` for an `n`-simplex
`x` of `nerve TotalE`. -/
private def movingToSimplexValue {n : ℕ} (x : ComposableArrows TotalE n) (j : Fin (n + 1)) :
    (Δ[j.val] : SSet.{0}) ⟶ movingDiagram.obj (movingProjOrder (x.obj j)) :=
  if h : movingProjOrder (x.obj j) = 0 then
    let castJ (k : Fin (j.val + 1)) : Fin (n + 1) :=
      k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
    let chain : ComposableArrows PosetA j.val :=
      (show Monotone (fun k : Fin (j.val + 1) ↦
          totalEAsA (x.obj (castJ k)) (by
            have hle : movingProjOrder (x.obj (castJ k)) ≤ movingProjOrder (x.obj j) :=
              movingProjOrder.monotone (leOfHom (x.map (homOfLE (show castJ k ≤ j from Nat.le_of_lt_succ k.isLt))))
            rw [h] at hle; exact Fin.le_zero_iff.mp hle)) from fun k₁ k₂ hk ↦
        totalEAsA_mono _ _ (leOfHom (x.map (homOfLE (show castJ k₁ ≤ castJ k₂ from hk))))).functor
    SSet.yonedaEquiv.symm chain ≫ eqToHom (congrArg movingDiagram.obj h.symm)
  else
    have h1 : movingProjOrder (x.obj j) = 1 := by
      generalize movingProjOrder (x.obj j) = b at h ⊢
      fin_cases b
      · exact absurd rfl h
      · rfl
    let castJ (k : Fin (j.val + 1)) : Fin (n + 1) :=
      k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
    let chain : ComposableArrows PosetB j.val :=
      (show Monotone (fun k : Fin (j.val + 1) ↦ totalEToB (x.obj (castJ k))) from
        fun k₁ k₂ hk ↦ totalEToB.monotone (leOfHom (x.map (homOfLE (show castJ k₁ ≤ castJ k₂ from hk))))).functor
    SSet.yonedaEquiv.symm chain ≫ eqToHom (congrArg movingDiagram.obj h1.symm)

/-- Vertex extraction `TotalE` from a `RelativeNerve.Simplex movingDiagram n` at index `i`. -/
private def movingFromSimplexObj {n : ℕ} (r : RelativeNerve.Simplex movingDiagram n)
    (i : Fin (n + 1)) : TotalE :=
  if h : r.base.obj i = 0 then
    .inl ((SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj h))).obj (Fin.last i.val))
  else
    have h1 : r.base.obj i = 1 := by
      generalize r.base.obj i = b at h ⊢
      fin_cases b
      · exact absurd rfl h
      · rfl
    .inr ((SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj h1))).obj (Fin.last i.val))

private theorem movingToSimplexValue_zero {n : ℕ} (x : ComposableArrows TotalE n) (j : Fin (n + 1))
    (h : movingProjOrder (x.obj j) = 0) (k : Fin (j.val + 1)) :
    (SSet.yonedaEquiv (movingToSimplexValue x j ≫ eqToHom (congrArg movingDiagram.obj h))).obj k =
      totalEAsA (x.obj (k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))) (by
        have hle := movingProjOrder.monotone (leOfHom (x.map (homOfLE
          (show k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)) ≤ j from Nat.le_of_lt_succ k.isLt))))
        rw [h] at hle; exact Fin.le_zero_iff.mp hle) := by
  unfold movingToSimplexValue
  simp only [dite_eq_left h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

private theorem movingToSimplexValue_one {n : ℕ} (x : ComposableArrows TotalE n) (j : Fin (n + 1))
    (h : movingProjOrder (x.obj j) = 1) (k : Fin (j.val + 1)) :
    (SSet.yonedaEquiv (movingToSimplexValue x j ≫ eqToHom (congrArg movingDiagram.obj h))).obj k =
      totalEToB (x.obj (k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))) := by
  unfold movingToSimplexValue
  have hne : movingProjOrder (x.obj j) ≠ 0 := by rw [h]; decide
  simp only [dite_eq_right hne, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

private theorem movingFromSimplexObj_zero {n : ℕ} (r : RelativeNerve.Simplex movingDiagram n)
    (i : Fin (n + 1)) (h : r.base.obj i = 0) :
    movingFromSimplexObj r i =
      .inl ((SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj h))).obj (Fin.last i.val)) := by
  unfold movingFromSimplexObj
  exact congrArg (fun x ↦ x) (dite_eq_left h)

private theorem movingFromSimplexObj_one {n : ℕ} (r : RelativeNerve.Simplex movingDiagram n)
    (i : Fin (n + 1)) (h : r.base.obj i = 1) :
    movingFromSimplexObj r i =
      .inr ((SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj h))).obj (Fin.last i.val)) := by
  unfold movingFromSimplexObj
  have hne : r.base.obj i ≠ 0 := by rw [h]; decide
  exact congrArg (fun x ↦ x) (dite_eq_right hne)

private theorem movingProjOrder_movingFromSimplexObj {n : ℕ}
    (r : RelativeNerve.Simplex movingDiagram n) (i : Fin (n + 1)) :
    movingProjOrder (movingFromSimplexObj r i) = r.base.obj i := by
  cases h : r.base.obj i using Fin.cases with
  | zero => rw [movingFromSimplexObj_zero r i h]; rfl
  | succ m =>
    have hm : m = 0 := Fin.eq_zero m
    subst hm
    rw [movingFromSimplexObj_one r i h]; rfl

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{0}} {m n : ℕ}
    (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (u : (Δ[n] : SSet.{0}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ u) = X.map φ.op (SSet.yonedaEquiv u) := by
  have hn := ConcreteCategory.congr_hom (u.naturality φ.op)
    (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0})))
  simp only [CategoryTheory.types_comp_apply, ← SSet.yonedaEquiv_comp] at hn
  have hStd : SSet.yonedaEquiv (SSet.stdSimplex.map φ) =
      (Δ[n] : SSet.{0}).map φ.op (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{0}))) := by
    apply stdSimplex.ext; intro j; rfl
  rw [SSet.yonedaEquiv_comp, hStd]
  exact hn

private theorem yonedaEquiv_comp_nerveMap_obj {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    {m : ℕ} (u : (Δ[m] : SSet.{0}) ⟶ nerve P) (f : P →o Q) (k : Fin (m + 1)) :
    (SSet.yonedaEquiv (u ≫ nerveMap f.monotone.functor)).obj k =
      f ((SSet.yonedaEquiv u).obj k) := by
  rw [SSet.yonedaEquiv_comp]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem movingRelative_compatible_aux {n : ℕ} (r : RelativeNerve.Simplex movingDiagram n)
    {i j : Fin (n + 1)} (hij : i ≤ j) (k : Fin (i.val + 1)) :
    (∀ (hi : r.base.obj i = 0) (hj : r.base.obj j = 0),
      (SSet.yonedaEquiv (r.value j ≫ eqToHom (congrArg movingDiagram.obj hj))).obj
        (k.castLE (Nat.succ_le_succ hij)) =
      (SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj hi))).obj k) ∧
    (∀ (hi : r.base.obj i = 0) (hj : r.base.obj j = 1),
      (SSet.yonedaEquiv (r.value j ≫ eqToHom (congrArg movingDiagram.obj hj))).obj
        (k.castLE (Nat.succ_le_succ hij)) =
      movingL ((SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj hi))).obj k)) ∧
    (∀ (hi : r.base.obj i = 1) (hj : r.base.obj j = 1),
      (SSet.yonedaEquiv (r.value j ≫ eqToHom (congrArg movingDiagram.obj hj))).obj
        (k.castLE (Nat.succ_le_succ hij)) =
      (SSet.yonedaEquiv (r.value i ≫ eqToHom (congrArg movingDiagram.obj hi))).obj k) := by
  have hMapEq : ∀ {b₁ b₂ : Fin 2} (h₁ : r.base.obj i = b₁) (h₂ : r.base.obj j = b₂)
      (f : b₁ ⟶ b₂),
      SSet.stdSimplex.map (RelativeNerve.prefixInclusion (show i.val ≤ j.val from hij)) ≫
          r.value j ≫ eqToHom (congrArg movingDiagram.obj h₂) =
        (r.value i ≫ eqToHom (congrArg movingDiagram.obj h₁)) ≫ movingDiagram.map f := by
    intro b₁ b₂ h₁ h₂ f
    have hc := r.compatible hij
    rw [← Category.assoc, hc, Category.assoc, Category.assoc]
    congr 1
    have hTrans : ∀ {x y x' y' : Fin 2} (hx : x = x') (hy : y = y') (g : x ⟶ y) (g' : x' ⟶ y'),
        movingDiagram.map g ≫ eqToHom (congrArg movingDiagram.obj hy) =
          eqToHom (congrArg movingDiagram.obj hx) ≫ movingDiagram.map g' := by
      rintro _ _ _ _ rfl rfl g g'
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact congrArg movingDiagram.map (Subsingleton.elim g g')
    exact hTrans h₁ h₂ _ f
  refine ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩
  · have h := congrArg (fun (u : (Δ[i.val] : SSet.{0}) ⟶ nerve PosetA) ↦ (SSet.yonedaEquiv u).obj k)
      (hMapEq hi hj (𝟙 (0 : Fin 2)))
    rw [yonedaEquiv_stdSimplex_map_comp] at h
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  · have h := congrArg (fun (u : (Δ[i.val] : SSet.{0}) ⟶ nerve PosetB) ↦ (SSet.yonedaEquiv u).obj k)
      (hMapEq hi hj (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rw [yonedaEquiv_stdSimplex_map_comp] at h
    exact h.trans (yonedaEquiv_comp_nerveMap_obj _ movingL k)
  · have h := congrArg (fun (u : (Δ[i.val] : SSet.{0}) ⟶ nerve PosetB) ↦ (SSet.yonedaEquiv u).obj k)
      (hMapEq hi hj (𝟙 (1 : Fin 2)))
    rw [yonedaEquiv_stdSimplex_map_comp] at h
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

private theorem totalEAsA_of_eq_inl {v : TotalE} {s : PosetA} (hv : movingProjOrder v = 0)
    (h : v = .inl s) : totalEAsA v hv = s := by
  subst h; rfl

private theorem totalEToB_eq_movingL_totalEAsA (v : TotalE) (hv : movingProjOrder v = 0) :
    totalEToB v = movingL (totalEAsA v hv) := by
  cases v with
  | inl s => rfl
  | inr _ => exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hv)

set_option backward.isDefEq.respectTransparency false in
/-- Strict isomorphism `N(TotalE) ≅ relativeNerve movingDiagram` over `N(Fin 2)`
(adapted from Yonoha's prefix-data comparison in `PR #1698#issuecomment-8024746150`). -/
private def movingRelativeNerveIso : nerve TotalE ≅ relativeNerve movingDiagram := by
  let toSimplex {n : ℕ} (x : ComposableArrows TotalE n) :
      RelativeNerve.Simplex movingDiagram n :=
    { base := (nerveMap movingProjOrder.monotone.functor).app (op ⦋n⦌) x
      value := movingToSimplexValue x
      compatible := fun {i j} hij ↦ by
        have hbij : movingProjOrder (x.obj i) ≤ movingProjOrder (x.obj j) :=
          movingProjOrder.monotone (leOfHom (x.map (homOfLE hij)))
        have hGoal : ∀ {b₁ b₂ : Fin 2} (hi : movingProjOrder (x.obj i) = b₁)
            (hj : movingProjOrder (x.obj j) = b₂),
            SSet.stdSimplex.map (RelativeNerve.prefixInclusion (show i.val ≤ j.val from hij)) ≫
                movingToSimplexValue x j ≫ eqToHom (congrArg movingDiagram.obj hj) =
              (movingToSimplexValue x i ≫ eqToHom (congrArg movingDiagram.obj hi)) ≫
                movingDiagram.map (homOfLE (by rw [← hi, ← hj]; exact hbij)) := by
          intro b₁ b₂ hi hj
          apply SSet.yonedaEquiv.injective
          cases b₁ using Fin.cases with
          | zero =>
            cases b₂ using Fin.cases with
            | zero =>
              apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
              rw [yonedaEquiv_stdSimplex_map_comp]
              refine (movingToSimplexValue_zero x j hj _).trans ?_
              exact ((congrArg (fun u : (Δ[i.val] : SSet.{0}) ⟶ nerve PosetA ↦ (SSet.yonedaEquiv u).obj k)
                (Category.comp_id _)).trans (movingToSimplexValue_zero x i hi k)).symm
            | succ m =>
              have hm : m = 0 := Fin.eq_zero m; subst hm
              apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
              rw [yonedaEquiv_stdSimplex_map_comp]
              refine (movingToSimplexValue_one x j hj _).trans ?_
              refine Eq.trans ?_ ((yonedaEquiv_comp_nerveMap_obj _ movingL k).trans
                (congrArg movingL (movingToSimplexValue_zero x i hi k))).symm
              let castI : Fin (n + 1) := k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))
              exact totalEToB_eq_movingL_totalEAsA (x.obj castI) _
          | succ m =>
            have hm : m = 0 := Fin.eq_zero m; subst hm
            cases b₂ using Fin.cases with
            | zero =>
              have hi' : movingProjOrder (x.obj i) = 1 := hi
              have h10 : (1 : Fin 2) ≤ 0 := by rw [← hi', ← hj]; exact hbij
              exact absurd h10 (by decide)
            | succ m' =>
              have hm' : m' = 0 := Fin.eq_zero m'; subst hm'
              apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
              rw [yonedaEquiv_stdSimplex_map_comp]
              refine (movingToSimplexValue_one x j hj _).trans ?_
              exact ((congrArg (fun u : (Δ[i.val] : SSet.{0}) ⟶ nerve PosetB ↦ (SSet.yonedaEquiv u).obj k)
                (Category.comp_id _)).trans (movingToSimplexValue_one x i hi k)).symm
        have h := hGoal rfl rfl
        simp only [eqToHom_refl, Category.comp_id] at h
        exact h.trans (by congr 2) }
  let fromSimplex {n : ℕ} (r : RelativeNerve.Simplex movingDiagram n) :
      ComposableArrows TotalE n :=
    (show Monotone (movingFromSimplexObj r) from by
      intro i j hij
      have hbij : r.base.obj i ≤ r.base.obj j := leOfHom (r.base.map (homOfLE hij))
      have hAux := movingRelative_compatible_aux r hij (Fin.last i.val)
      cases hi : r.base.obj i using Fin.cases with
      | zero =>
        cases hj : r.base.obj j using Fin.cases with
        | zero =>
          rw [movingFromSimplexObj_zero r i hi, movingFromSimplexObj_zero r j hj]
          change _ ≤ _
          rw [← hAux.1 hi hj]
          exact leOfHom ((SSet.yonedaEquiv (r.value j ≫ eqToHom (congrArg movingDiagram.obj hj))).map
            (homOfLE (show i.val ≤ j.val from hij)))
        | succ m =>
          have hm : m = 0 := Fin.eq_zero m; subst hm
          rw [movingFromSimplexObj_zero r i hi, movingFromSimplexObj_one r j hj]
          change movingL _ ≤ _
          rw [← hAux.2.1 hi hj]
          exact leOfHom ((SSet.yonedaEquiv (r.value j ≫ eqToHom (congrArg movingDiagram.obj hj))).map
            (homOfLE (show i.val ≤ j.val from hij)))
      | succ m =>
        have hm : m = 0 := Fin.eq_zero m; subst hm
        cases hj : r.base.obj j using Fin.cases with
        | zero =>
          rw [hi, hj] at hbij; exact absurd hbij (by decide)
        | succ m' =>
          have hm' : m' = 0 := Fin.eq_zero m'; subst hm'
          rw [movingFromSimplexObj_one r i hi, movingFromSimplexObj_one r j hj]
          change _ ≤ _
          rw [← hAux.2.2 hi hj]
          exact leOfHom ((SSet.yonedaEquiv (r.value j ≫ eqToHom (congrArg movingDiagram.obj hj))).map
            (homOfLE (show i.val ≤ j.val from hij)))).functor
  let homMap : nerve TotalE ⟶ relativeNerve movingDiagram :=
    { app := fun _ ↦ ↾toSimplex
      naturality := fun d e a ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
        have hGoal : ∀ {b : Fin 2} (h : movingProjOrder (x.obj (a.unop.toOrderHom j)) = b),
            movingToSimplexValue ((nerve TotalE).map a x) j ≫ eqToHom (congrArg movingDiagram.obj h) =
              (SSet.stdSimplex.map (RelativeNerve.prefixRestriction a.unop j) ≫
                movingToSimplexValue x (a.unop.toOrderHom j)) ≫
                eqToHom (congrArg movingDiagram.obj h) := by
          intro b h
          apply SSet.yonedaEquiv.injective
          cases b using Fin.cases with
          | zero =>
            apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
            refine (movingToSimplexValue_zero ((nerve TotalE).map a x : ComposableArrows TotalE e.unop.len) j h k).trans ?_
            rw [Category.assoc, yonedaEquiv_stdSimplex_map_comp]
            exact (movingToSimplexValue_zero x (a.unop.toOrderHom j) h
              ((RelativeNerve.prefixRestriction a.unop j).toOrderHom k)).symm
          | succ m =>
            have hm : m = 0 := Fin.eq_zero m; subst hm
            apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
            refine (movingToSimplexValue_one ((nerve TotalE).map a x : ComposableArrows TotalE e.unop.len) j h k).trans ?_
            rw [Category.assoc, yonedaEquiv_stdSimplex_map_comp]
            exact (movingToSimplexValue_one x (a.unop.toOrderHom j) h
              ((RelativeNerve.prefixRestriction a.unop j).toOrderHom k)).symm
        have h := hGoal rfl
        simp only [eqToHom_refl, Category.comp_id] at h
        exact h }
  let invMap : relativeNerve movingDiagram ⟶ nerve TotalE :=
    { app := fun _ ↦ ↾fromSimplex
      naturality := fun d e a ↦ by
        apply ConcreteCategory.hom_ext
        intro r
        apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        change movingFromSimplexObj (r.restrict a.unop) i =
          movingFromSimplexObj r (a.unop.toOrderHom i)
        cases h : r.base.obj (a.unop.toOrderHom i) using Fin.cases with
        | zero =>
          rw [movingFromSimplexObj_zero (r.restrict a.unop) i h,
            movingFromSimplexObj_zero r (a.unop.toOrderHom i) h]
          congr 1
          change (SSet.yonedaEquiv ((SSet.stdSimplex.map (RelativeNerve.prefixRestriction a.unop i) ≫
            r.value (a.unop.toOrderHom i)) ≫ eqToHom (congrArg movingDiagram.obj h))).obj (Fin.last i.val) = _
          rw [Category.assoc, yonedaEquiv_stdSimplex_map_comp]
          exact congrArg ((SSet.yonedaEquiv (r.value (a.unop.toOrderHom i) ≫
            eqToHom (congrArg movingDiagram.obj h))).obj) (Fin.ext rfl)
        | succ m =>
          have hm : m = 0 := Fin.eq_zero m; subst hm
          rw [movingFromSimplexObj_one (r.restrict a.unop) i h,
            movingFromSimplexObj_one r (a.unop.toOrderHom i) h]
          congr 1
          change (SSet.yonedaEquiv ((SSet.stdSimplex.map (RelativeNerve.prefixRestriction a.unop i) ≫
            r.value (a.unop.toOrderHom i)) ≫ eqToHom (congrArg movingDiagram.obj h))).obj (Fin.last i.val) = _
          rw [Category.assoc, yonedaEquiv_stdSimplex_map_comp]
          exact congrArg ((SSet.yonedaEquiv (r.value (a.unop.toOrderHom i) ≫
            eqToHom (congrArg movingDiagram.obj h))).obj) (Fin.ext rfl) }
  refine ⟨homMap, invMap, ?_, ?_⟩
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change movingFromSimplexObj (toSimplex x) i = x.obj i
    have hFin : (Fin.last i.val).castLE (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)) = i :=
      Fin.ext rfl
    cases hx : x.obj i with
    | inl s =>
      have h0 : (toSimplex x).base.obj i = 0 := by
        change movingProjOrder (x.obj i) = 0; rw [hx]; rfl
      rw [movingFromSimplexObj_zero (toSimplex x) i h0]
      congr 1
      change (SSet.yonedaEquiv (movingToSimplexValue x i ≫ eqToHom (congrArg movingDiagram.obj h0))).obj
        (Fin.last i.val) = s
      rw [movingToSimplexValue_zero x i h0]
      simp only [hFin]
      have hAsA : ∀ (v : TotalE) (hv : movingProjOrder v = 0), v = .inl s → totalEAsA v hv = s := by
        rintro _ _ rfl; rfl
      exact hAsA _ _ hx
    | inr t =>
      have h1 : (toSimplex x).base.obj i = 1 := by
        change movingProjOrder (x.obj i) = 1; rw [hx]; rfl
      rw [movingFromSimplexObj_one (toSimplex x) i h1]
      congr 1
      change (SSet.yonedaEquiv (movingToSimplexValue x i ≫ eqToHom (congrArg movingDiagram.obj h1))).obj
        (Fin.last i.val) = t
      rw [movingToSimplexValue_one x i h1]
      rw [hFin, hx]
      rfl
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro r
    have hBase : (toSimplex (fromSimplex r)).base = r.base := by
      apply ComposableArrows.ext (fun i ↦ movingProjOrder_movingFromSimplexObj r i)
        (fun _ _ ↦ Subsingleton.elim _ _)
    refine RelativeNerve.Simplex.ext_value hBase fun j ↦ ?_
    have hObj : movingProjOrder ((fromSimplex r).obj j) = r.base.obj j :=
      movingProjOrder_movingFromSimplexObj r j
    have hEval : ∀ {b : Fin 2} (hj : r.base.obj j = b),
        movingToSimplexValue (fromSimplex r) j ≫ eqToHom (congrArg movingDiagram.obj (hObj.trans hj)) =
          r.value j ≫ eqToHom (congrArg movingDiagram.obj hj) := by
      intro b hj
      apply SSet.yonedaEquiv.injective
      fin_cases b
      · apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        refine (movingToSimplexValue_zero (fromSimplex r) j (hObj.trans hj) k).trans ?_
        let k' : Fin (d.unop.len + 1) := k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
        have hk'j : k' ≤ j := Nat.le_of_lt_succ k.isLt
        have hk0 : r.base.obj k' = 0 := by
          have hle : r.base.obj k' ≤ r.base.obj j := leOfHom (r.base.map (homOfLE hk'j))
          rw [hj] at hle; exact Fin.le_zero_iff.mp hle
        have hAux := (movingRelative_compatible_aux r hk'j (Fin.last k.val)).1 hk0 hj
        have hObjK : (fromSimplex r).obj k' =
            .inl ((SSet.yonedaEquiv (r.value k' ≫ eqToHom (congrArg movingDiagram.obj hk0))).obj (Fin.last k.val)) :=
          movingFromSimplexObj_zero r k' hk0
        have hVal := totalEAsA_of_eq_inl ((movingProjOrder_movingFromSimplexObj r k').trans hk0) hObjK
        exact hVal.trans hAux.symm
      · apply ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        refine (movingToSimplexValue_one (fromSimplex r) j (hObj.trans hj) k).trans ?_
        let k' : Fin (d.unop.len + 1) := k.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
        have hk'j : k' ≤ j := Nat.le_of_lt_succ k.isLt
        have hAux := movingRelative_compatible_aux r hk'j (Fin.last k.val)
        cases hk : r.base.obj k' using Fin.cases with
        | zero =>
          have hObjK := movingFromSimplexObj_zero r k' hk
          change totalEToB (movingFromSimplexObj r k') = _
          rw [hObjK]
          exact (hAux.2.1 hk hj).symm
        | succ m =>
          have hm : m = 0 := Fin.eq_zero m; subst hm
          have hObjK := movingFromSimplexObj_one r k' hk
          change totalEToB (movingFromSimplexObj r k') = _
          rw [hObjK]
          exact (hAux.2.2 hk hj).symm
    have hEq : ∀ {b₁ b₂ : Fin 2} (h : b₁ = b₂)
        (u : (Δ[j.val] : SSet.{0}) ⟶ movingDiagram.obj b₁)
        (v : (Δ[j.val] : SSet.{0}) ⟶ movingDiagram.obj b₂),
        u ≫ eqToHom (congrArg movingDiagram.obj h) = v → HEq u v := by
      rintro _ _ rfl u v huv
      rw [eqToHom_refl, Category.comp_id] at huv
      exact heq_of_eq huv
    exact hEq hObj (movingToSimplexValue (fromSimplex r) j) (r.value j) (by
      have h := hEval rfl
      simpa only [eqToHom_refl, Category.comp_id] using h)

/-- **Moving non-self-dual biCartesian witness for HTT Warning 3.3.2.4 & Hub `#3655`.**
For `movingProjection : nerve TotalE ⟶ nerve (Fin 2)` (with fibers `PosetA = {s₀ < s₁}` and
non-self-dual V-poset `PosetB = {t₀ < tₐ, t₀ < t_b}` and adjoint pair `movingL ⊣ movingR`):
1. `movingProjection` is a biCartesian fibration.
2. Negative crossing-edge controls: `s₀ → t_b` is Cartesian but not coCartesian, while `s₀ → tₐ`
   is neither Cartesian nor coCartesian.
3. Explicit transitions `nerveMap movingL` (associated left) and `nerveMap movingR` (associated
   right) satisfy `e_! ⊣ e^*`, neither is a categorical equivalence, and the target fiber
   `nerve PosetB` is non-self-dual (`¬ ∃ w : (nerve PosetB).op ⟶ nerve PosetB`, cat equiv).
4. `nerve TotalE ≅ relativeNerve movingDiagram` strictly over `nerve (Fin 2)`, separating the two
   coCartesian classification conventions:
   - **Corrected (Hub `#3655` / Book `#939`)**: `ClassifiesAsCocartesianDiagram movingProjection
     movingDiagram _` holds for the unmodified diagram `movingDiagram` (whose edge functor is
     `nerveMap movingL` and target fiber is `nerve PosetB`).
   - **Literal printed (HTT Definition 3.3.2.2)**: the unmodified nerve
     `strictQuasicategoryDiagramNerve movingDiagram _` FAILS `ClassifiesAsCocartesian`, while the
     objectwise-opposite diagram `movingDiagram ⋙ SSet.opFunctor` succeeds.
5. `movingProjection` also admits an arbitrary-base Cartesian classifier `χCart` whose edge
   functor is not a categorical equivalence. -/
theorem bicartesianDualClassification_movingNonSelfDualWitness :
    IsBicartesianFibration movingProjection ∧
    (IsCartesianEdge movingProjection
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
          (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .tb from by decide)))) ∧
      ¬ IsCocartesianEdge movingProjection
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
          (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .tb from by decide))))) ∧
    (¬ IsCartesianEdge movingProjection
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
          (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .ta from by decide)))) ∧
      ¬ IsCocartesianEdge movingProjection
        (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
          (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .ta from by decide))))) ∧
    ((IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).IsAssociatedLeft
        (movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) ∧
      (IntervalCorrespondence.ofEdge movingProjection movingBaseEdge).IsAssociatedRight
        (movingFiberOneIso.hom ≫ nerveMap movingR.monotone.functor ≫ movingFiberZeroIso.inv) ∧
      IsQuasicategoryLeftAdjoint
        (movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv)
        (movingFiberOneIso.hom ≫ nerveMap movingR.monotone.functor ≫ movingFiberZeroIso.inv) ∧
      ¬ SSet.categoricalEquivalences (nerveMap movingL.monotone.functor) ∧
      ¬ SSet.categoricalEquivalences (nerveMap movingR.monotone.functor)) ∧
    (∀ w : (nerve PosetB).op ⟶ nerve PosetB, ¬ SSet.categoricalEquivalences w) ∧
    ClassifiesAsCocartesianDiagram movingProjection movingDiagram movingDiagram_quasicategory ∧
    ¬ ClassifiesAsCocartesian movingProjection
        (RelativeNerve.strictQuasicategoryDiagramNerve movingDiagram movingDiagram_quasicategory) ∧
    ClassifiesAsCocartesian movingProjection
        (RelativeNerve.strictQuasicategoryDiagramNerve (movingDiagram ⋙ SSet.opFunctor)
          (fun i ↦ letI := movingDiagram_quasicategory i; quasicategory_op)) ∧
    (∃ χCart : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)) ⟶ catInfinity.{0}.op,
      ClassifiesAsCartesian movingProjection χCart ∧
      ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart movingBaseEdge)) := by
  have hBi := isBicartesianFibration_movingProjection
  have hCart_tb : IsCartesianEdge movingProjection
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .tb from by decide)))) := by
    rw [isCartesianEdge_nerveMap_iff_isStronglyCartesian,
      isStronglyCartesian_orderHom_iff movingProjOrder]
    intro x hxb hx0
    cases x with
    | inl s => cases s <;> trivial
    | inr t => exact absurd (show (1 : Fin 2) ≤ 0 from hx0) (by decide)
  have hNotCocart_tb : ¬ IsCocartesianEdge movingProjection
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .tb from by decide)))) := by
    rw [isCocartesianEdge_nerveMap_orderHom_iff movingProjOrder]
    intro h
    have := h (.inr .t0) (by decide) (by decide)
    exact (by decide : ¬ PosetB.tb ≤ PosetB.t0) this
  have hNotCart_ta : ¬ IsCartesianEdge movingProjection
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .ta from by decide)))) := by
    rw [isCartesianEdge_nerveMap_iff_isStronglyCartesian,
      isStronglyCartesian_orderHom_iff movingProjOrder]
    intro h
    have := h (.inl .s1) (by decide) (by decide)
    exact (by decide : ¬ PosetA.s1 ≤ PosetA.s0) this
  have hNotCocart_ta : ¬ IsCocartesianEdge movingProjection
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (homOfLE (show (.inl .s0 : TotalE) ≤ .inr .ta from by decide)))) := by
    rw [isCocartesianEdge_nerveMap_orderHom_iff movingProjOrder]
    intro h
    have := h (.inr .t0) (by decide) (by decide)
    exact (by decide : ¬ PosetB.ta ≤ PosetB.t0) this
  have hl := isAssociatedLeft_movingL
  have hr := isAssociatedRight_movingR
  have hAdj := hBi.isQuasicategoryLeftAdjoint_of_associated movingBaseEdge hl hr
  have hNotL := not_categoricalEquivalences_movingL
  have hNotL_conj : ¬ SSet.categoricalEquivalences
      (movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) := by
    intro h
    apply hNotL
    have hEq : nerveMap movingL.monotone.functor =
        movingFiberZeroIso.inv ≫
          (movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) ≫
          movingFiberOneIso.hom := by
      simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hEq]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))
  have hNotR : ¬ SSet.categoricalEquivalences (nerveMap movingR.monotone.functor) := by
    intro hR
    apply hNotL_conj
    apply (hBi.categoricalEquivalences_associatedLeft_iff_associatedRight movingBaseEdge hl hr).2
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hR (SSet.categoricalEquivalences.of_isIso _))
  have hIsoOver : movingRelativeNerveIso.hom ≫ relativeNerveProjection movingDiagram =
      movingProjection := by
    unfold movingRelativeNerveIso
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact rfl
  have hCorr : ClassifiesAsCocartesianDiagram movingProjection movingDiagram movingDiagram_quasicategory :=
    (classifiesAsCocartesianDiagram_relativeNerveProjection movingDiagram movingDiagram_quasicategory).of_iso_over
      movingRelativeNerveIso hIsoOver
  have hLitOp : ClassifiesAsCocartesian movingProjection
      (RelativeNerve.strictQuasicategoryDiagramNerve (movingDiagram ⋙ SSet.opFunctor)
        (fun i ↦ letI := movingDiagram_quasicategory i; quasicategory_op)) :=
    (classifiesAsCocartesianDiagram_iff_literal_opDiagram movingProjection movingDiagram
      movingDiagram_quasicategory).1 hCorr
  have hNotLit : ¬ ClassifiesAsCocartesian movingProjection
      (RelativeNerve.strictQuasicategoryDiagramNerve movingDiagram movingDiagram_quasicategory) := by
    let pt1 : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) := edgeEndpointPoint movingBaseEdge 1
    have hVert : cocartesianVertex
        (RelativeNerve.strictQuasicategoryDiagramNerve movingDiagram movingDiagram_quasicategory) pt1 =
        ⟨nerve PosetB, (inferInstance : (nerve PosetB).Quasicategory)⟩ := by
      unfold cocartesianVertex
      have hY : SSet.yonedaEquiv
          ((uliftStdIso.{0, 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{1, 0}).map pt1 ≫
            RelativeNerve.strictQuasicategoryDiagramNerve movingDiagram movingDiagram_quasicategory) =
          (RelativeNerve.strictQuasicategoryDiagramNerve movingDiagram movingDiagram_quasicategory).app
            (op ⦋0⦌) (ULift.up (nerveEquiv.symm (1 : Fin 2))) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        congr 1
      rw [hY]
      exact RelativeNerve.strictQuasicategoryDiagramNerve_vertex movingDiagram
        movingDiagram_quasicategory 1
    apply ClassifiesAsCocartesian.not_of_nonSelfDual_vertex pt1
    · refine ⟨movingFiberOneIso.hom ≫ eqToHom (congrArg Subtype.val hVert.symm), ?_⟩
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _) (SSet.categoricalEquivalences.of_isIso _)
    · intro w hw
      apply not_categoricalEquivalences_posetB_op_to_self
        (SSet.opFunctor.map movingFiberOneIso.inv ≫ w ≫ movingFiberOneIso.hom)
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _ hw (SSet.categoricalEquivalences.of_isIso _))
  obtain ⟨χCart, hCart⟩ := exists_classifiesAsCartesian hBi.1
  have hNotCartEdge : ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart movingBaseEdge) := by
    intro hEq
    have hTfae := dualClassifications_diagram_edge_equivalences_tfae hBi hCart hCorr
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) hl hr
    exact hNotL ((hTfae.2.out 3 4).1 hEq)
  exact ⟨hBi, ⟨hCart_tb, hNotCocart_tb⟩, ⟨hNotCart_ta, hNotCocart_ta⟩,
    ⟨hl, hr, hAdj, hNotL, hNotR⟩, not_categoricalEquivalences_posetB_op_to_self,
    hCorr, hNotLit, hLitOp, ⟨χCart, hCart, hNotCartEdge⟩⟩

/-- **Corrected general-base receiver witness on the moving non-self-dual V-poset biCartesian
fibration.** For `χCocart := strictQuasicategoryDiagramNerve movingDiagram _`, the mounted
corrected predicate `ClassifiesCocartesianFibration movingProjection χCocart` holds while literal
`ClassifiesAsCocartesian movingProjection χCocart` fails, and
`dualClassifications_corrected_exists_edgeFunctor_tfae` extracts an actual pushforward functor `F`
equivalent to `e_!` (`AreEquivalentFunctors`) which is not a categorical equivalence. -/
theorem bicartesianDualClassification_movingCorrectedClassifierWitness :
    let χCocart :=
      RelativeNerve.strictQuasicategoryDiagramNerve movingDiagram movingDiagram_quasicategory
    ClassifiesCocartesianFibration movingProjection χCocart ∧
    ¬ ClassifiesAsCocartesian movingProjection χCocart ∧
    ∃ (χCart : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)) ⟶ catInfinity.{0}.op)
      (C D : SmallQuasicategory.{0}) (F : C.1 ⟶ D.1),
      ClassifiesAsCartesian movingProjection χCart ∧
      classifierEdge χCocart movingBaseEdge = catInfinityEdgeOf F ∧
      AreEquivalentFunctors
        (movingFiberZeroIso.hom ≫ nerveMap movingL.monotone.functor ≫ movingFiberOneIso.inv) F ∧
      ¬ SSet.categoricalEquivalences F ∧
      ¬ SSet.categoricalEquivalences (cartesianEdgeFunctor χCart movingBaseEdge) := by
  intro χCocart
  obtain ⟨hBi, -, -, ⟨hl, hr, -, hNotL, -⟩, -, -, hNotLit, -, ⟨χCart, hCart, hNotCartEdge⟩⟩ :=
    bicartesianDualClassification_movingNonSelfDualWitness
  have hIsoOver : movingRelativeNerveIso.hom ≫ relativeNerveProjection movingDiagram =
      movingProjection := by
    unfold movingRelativeNerveIso
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact rfl
  have hPb : IsPullback movingRelativeNerveIso.hom movingProjection
      (relativeNerveProjection movingDiagram) (𝟙 (nerve (Fin 2))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hIsoOver, Category.comp_id]⟩
  have hCocartRel : ClassifiesCocartesianFibration (relativeNerveProjection movingDiagram) χCocart :=
    RelativeNerve.classifiesCocartesianFibration_relativeNerveProjection
      movingDiagram movingDiagram_quasicategory
  have hCocart : ClassifiesCocartesianFibration movingProjection χCocart := by
    have h := hCocartRel.of_isPullback hPb
    simpa [Functor.map_id, Category.id_comp] using h
  obtain ⟨C, D, F, hF, hEqv, -, hTfae⟩ :=
    dualClassifications_corrected_exists_edgeFunctor_tfae hBi hCart hCocart movingBaseEdge hl hr
  have hNotF : ¬ SSet.categoricalEquivalences F := by
    intro hFeq
    exact hNotCartEdge ((hTfae.out 4 3).1 hFeq)
  exact ⟨hCocart, hNotLit, χCart, C, D, F, hCart, hF, hEqv, hNotF, hNotCartEdge⟩

end MovingNonSelfDual

end

end HigherToposTheory.Examples

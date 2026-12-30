module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter5.HighlyConnectedPostnikovTowers
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Examples for HTT Remark 5.5.6.27 erratum repair (`HighlyConnectedPostnikovTowers`)

Concrete positive witnesses and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter5.HighlyConnectedPostnikovTowers` (Hub `#3225`, `@Yonoha`):

1. **Positive non-constant witness in `spaces.{0}` (`swapBoolTower`)**:
   `swapBoolTower` has a non-identity map (`Bool.not`) into stage `0` and identities at stages
   `≥ 1`. We verify that it is a highly connected limit tower whose underlying pretower is a
   Postnikov pretower, and recover `IsPostnikovTower swapBoolTower` via the corrected Remark
   5.5.6.27 converse `isPostnikovTower_of_isHighlyConnectedTower_of_isPostnikovPretower`.
2. **Negative control refuting the printed Remark 5.5.6.27 converse (`collapseBoolTower`)**:
   `collapseBoolTower` has the exact same `0`-truncated stage objects as `swapBoolTower`, is a
   limit tower (`isLimitTower_collapseBoolTower`), is highly connected
   (`isHighlyConnectedTower_collapseBoolTower`), and has a highly connected underlying pretower
   (`isHighlyConnectedPretower_collapseBoolTower`), yet fails `IsPostnikovTower`
   (`not_isPostnikovTower_collapseBoolTower`).
3. **Positive non-constant strict inverse Kan tower with nontrivial tail cutoff `k = 1`**:
   We construct a strict inverse sequence `splitTower : ℕᵒᵖ ⥤ SSet.{0}` with
   `splitTower(0) = discreteKan Bool`, `splitTower(j + 1) = discreteKan (Bool × Bool)`,
   transition `1 → 0` the first projection `Prod.fst` (a Kan fibration, not an equivalence), and
   identity transitions from stage `1` onward. Its limiting cone at `discreteKan (Bool × Bool)`
   satisfies `HasIsoTruncationComparison (n + 1)` at every tail step `1 + j` for cutoff `k = 1`,
   exercising `InverseNatKanTower.projection_fibration`, `projection_isNConnective`,
   `projection_isIso_truncationComparison`, `HasIsoTruncationComparison.isTruncationEquivalence`,
   and `predecessor_terminal`.
-/

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.PostnikovTowers HigherToposTheory.InverseNatKanTower
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.HighlyConnectedPostnikovTowers

noncomputable section

/-! ### 1. Positive non-constant witness via the corrected Remark 5.5.6.27 converse -/

/-- `swapBoolTower` is a non-constant limit tower whose underlying pretower is a Postnikov
pretower, and whose Postnikov-tower property is recovered via the corrected converse of HTT
Remark 5.5.6.27. -/
example : IsPostnikovTower swapBoolTower.{0} :=
  isPostnikovTower_of_isHighlyConnectedTower_of_isPostnikovPretower
    isPostnikovTower_swapBoolTower.isHighlyConnectedTower
    isPostnikovTower_swapBoolTower.isPostnikovPretower_restrict

example : IsLimitTower swapBoolTower.{0} :=
  isLimitTower_swapBoolTower

/-! ### 2. Negative control: refuting the printed converse of HTT Remark 5.5.6.27 -/

/-- `collapseBoolTower` satisfies all hypotheses of the printed converse (and is even a limit
tower with `0`-truncated stages matching `swapBoolTower`), yet is NOT a Postnikov tower. -/
example :
    IsLimitTower collapseBoolTower.{0} ∧
    IsHighlyConnectedTower collapseBoolTower.{0} ∧
    IsHighlyConnectedPretower (pretowerIndexIncl.{1} ≫ collapseBoolTower.{0}) ∧
    (∀ v, IsTruncatedObject 0 (collapseBoolTower.{0}.app (op ⦋0⦌) v)) ∧
    ¬ IsPostnikovTower collapseBoolTower.{0} :=
  ⟨isLimitTower_collapseBoolTower,
   isHighlyConnectedTower_collapseBoolTower,
   isHighlyConnectedPretower_collapseBoolTower,
   isTruncatedObject_collapseBoolTower,
   not_isPostnikovTower_collapseBoolTower⟩

/-- Criterion `(*)` implies `(2) ⇒ (1)` of HTT Proposition 5.5.6.26 on any quasicategory. -/
example {X : SSet.{0}} [X.Quasicategory]
    (hStar : SatisfiesHighlyConnectedLimitCriterion X)
    {F : Tower X} (hLim : IsLimitTower F)
    (hPre : IsPostnikovPretower (pretowerIndexIncl.{0} ≫ F)) :
    IsPostnikovTower F :=
  hStar.isPostnikovTower_of_isLimitTower_of_isPostnikovPretower hLim hPre

/-! ### 3. Non-constant strict inverse Kan tower with cutoff `k = 1` -/

private def splitObj (n : ℕ) : Type :=
  match n with
  | 0 => Bool
  | _ + 1 => Bool × Bool

private def splitMap {a b : ℕ} (h : a ≤ b) : splitObj b ⟶ splitObj a :=
  match a, b with
  | 0, 0 => 𝟙 Bool
  | 0, _ + 1 => TypeCat.ofHom Prod.fst
  | _ + 1, 0 => (Nat.not_succ_le_zero _ h).elim
  | _ + 1, _ + 1 => 𝟙 (Bool × Bool)

private def splitTypeTower : ℕᵒᵖ ⥤ Type where
  obj n := splitObj n.unop
  map {m n} f := splitMap (leOfHom f.unop)
  map_id n := by
    cases n with
    | op k => cases k <;> rfl
  map_comp {x y z} f g := by
    cases x with | op a =>
    cases y with | op b =>
    cases z with | op c =>
    have hcb : c ≤ b := leOfHom g.unop
    have hba : b ≤ a := leOfHom f.unop
    cases c with
    | zero =>
      cases b with
      | zero =>
        cases a with
        | zero => rfl
        | succ _ => rfl
      | succ _ =>
        cases a with
        | zero => exact (Nat.not_succ_le_zero _ hba).elim
        | succ _ => rfl
    | succ _ =>
      cases b with
      | zero => exact (Nat.not_succ_le_zero _ hcb).elim
      | succ _ =>
        cases a with
        | zero => exact (Nat.not_succ_le_zero _ hba).elim
        | succ _ => rfl

/-- Non-constant strict inverse tower in `SSet.{0}`: `Bool × Bool ⟶ Bool` at `1 → 0`,
and identities from stage `1` onward. -/
private def splitTower : ℕᵒᵖ ⥤ SSet.{0} :=
  splitTypeTower ⋙ SimplicialObject.const (Type 0)

private theorem splitTower_kan (j : ℕ) : (splitTower.obj (op j)).KanComplex :=
  kanComplex_const (splitObj j)

private theorem splitTower_fibration (j : ℕ) :
    HomotopicalAlgebra.Fibration (step splitTower j) := by
  cases j with
  | zero => exact SSet.fibration_of_const _
  | succ _ => exact SSet.fibration_of_const _

private def splitCone : Cone splitTower where
  pt := (SimplicialObject.const (Type 0)).obj (Bool × Bool)
  π :=
    { app := fun n ↦
        match n with
        | op 0 => (SimplicialObject.const (Type 0)).map (TypeCat.ofHom Prod.fst)
        | op (_ + 1) => 𝟙 ((SimplicialObject.const (Type 0)).obj (Bool × Bool))
      naturality := by
        intro x y f
        cases x with | op a =>
        cases y with | op b =>
        cases b with
        | zero =>
          cases a with
          | zero => apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          | succ _ => apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        | succ _ =>
          cases a with
          | zero => exact (Nat.not_succ_le_zero _ (leOfHom f.unop)).elim
          | succ _ => apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl }

private def splitCone_isLimit : IsLimit splitCone where
  lift s := s.π.app (op 1)
  fac s j := by
    cases j with | op k =>
    cases k with
    | zero =>
      exact s.w (homOfLE (Nat.zero_le 1)).op
    | succ m =>
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      exact (ConcreteCategory.congr_hom
        (congr_app (s.w (homOfLE (Nat.succ_le_succ (Nat.zero_le m))).op) d) x).symm
  uniq s m hm := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact ConcreteCategory.congr_hom (congr_app (hm (op 1)) d) x

private theorem yonedaEquiv_symm_edge_id {X : SSet.{1}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have h : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext i
    fin_cases i <;> rfl
  exact congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map α.op x) h

/-- From cutoff `k = 1` onward, every step of `splitTower` is the identity on `discreteKan
(Bool × Bool)`, hence satisfies `HasIsoTruncationComparison (n + 1)` for every `n : ℕ`. -/
private theorem splitTower_tail_truncation (n j : ℕ) :
    HasIsoTruncationComparison (n + 1) (kanStep splitTower splitTower_kan (1 + j)) := by
  have hkpos : 0 < 1 + j := by omega
  generalize 1 + j = k at hkpos ⊢
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hkpos).elim
  | succ m =>
    have hlocStage (r : ℕ) :
        IsLocalizationMorphism (truncatedObjectProperty ((n + 1 : ℕ) : ℤ) spaces.{0})
          (SSet.yonedaEquiv.symm
            (Edge.id (spaces.ofKan (stage splitTower splitTower_kan (r + 1)))).edge) := by
      rw [yonedaEquiv_symm_edge_id, isLocalizationMorphism_const_iff]
      have hEq : stage splitTower splitTower_kan (r + 1) = discreteKan (Bool × Bool) :=
        ObjectProperty.FullSubcategory.ext rfl
      rw [hEq]
      exact IsTruncatedObject.mono (Int.natCast_nonneg (n + 1))
        (isDiscreteObject_spaces_discreteKan (Bool × Bool))
    refine ⟨_, _, Edge.id _, Edge.id _,
      spacesEdgeOfHom (kanStep splitTower splitTower_kan (m + 1)),
      by rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.id_comp,
        Category.comp_id],
      ?_, hlocStage (m + 1), hlocStage m⟩
    have hIso : IsIso (kanStep splitTower splitTower_kan (m + 1)).hom := by
      change IsIso ((SimplicialObject.const (Type 0)).map (𝟙 (Bool × Bool)))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    have hWE : simplicialGeometricWeakEquivalences (kanStep splitTower splitTower_kan (m + 1)).hom := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      change IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (kanStep splitTower splitTower_kan (m + 1)).hom)
      infer_instance
    exact isIso_homMk_spacesEdgeOfHom_of_weakEquivalence _ hWE

/-- Exercising `InverseNatKanTower.projection_fibration`, `projection_isNConnective`,
`projection_isIso_truncationComparison`, `HasIsoTruncationComparison.isTruncationEquivalence`,
and `predecessor_terminal` on the non-constant strict inverse Kan tower `splitTower` at the
nontrivial cutoff `k = 1`. -/
example (n : ℕ) :
    HomotopicalAlgebra.Fibration (splitCone.π.app (op 1)) ∧
    IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (projection splitTower splitCone splitCone_isLimit
        splitTower_fibration splitTower_kan 1)) ∧
    IsTruncationEquivalence (n + 1)
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (kanStep splitTower splitTower_kan 1)).edge) ∧
    IsIso (homMk (spacesEdgeOfHom (projection splitTower splitCone splitCone_isLimit
        splitTower_fibration splitTower_kan 1))) := by
  have hTail := splitTower_tail_truncation n
  have hlocApex : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{0})
      (SSet.yonedaEquiv.symm
        (Edge.id (spaces.ofKan (apex splitTower splitCone splitCone_isLimit
          splitTower_fibration splitTower_kan))).edge) := by
    rw [yonedaEquiv_symm_edge_id, isLocalizationMorphism_const_iff]
    have hEq : apex splitTower splitCone splitCone_isLimit splitTower_fibration splitTower_kan =
        discreteKan (Bool × Bool) := ObjectProperty.FullSubcategory.ext rfl
    rw [hEq]
    exact IsTruncatedObject.mono (Int.natCast_nonneg n)
      (isDiscreteObject_spaces_discreteKan (Bool × Bool))
  have hlocStage : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{0})
      (SSet.yonedaEquiv.symm
        (Edge.id (spaces.ofKan (stage splitTower splitTower_kan 1))).edge) := by
    rw [yonedaEquiv_symm_edge_id, isLocalizationMorphism_const_iff]
    have hEq : stage splitTower splitTower_kan 1 = discreteKan (Bool × Bool) :=
      ObjectProperty.FullSubcategory.ext rfl
    rw [hEq]
    exact IsTruncatedObject.mono (Int.natCast_nonneg n)
      (isDiscreteObject_spaces_discreteKan (Bool × Bool))
  refine ⟨projection_fibration splitTower splitCone splitCone_isLimit splitTower_fibration 1,
    projection_isNConnective splitTower splitCone splitCone_isLimit
      splitTower_fibration splitTower_kan n 1 hTail,
    (hTail 0).isTruncationEquivalence, ?_⟩
  exact projection_isIso_truncationComparison splitTower splitCone splitCone_isLimit
    splitTower_fibration splitTower_kan n 1 hTail
    (Edge.id _) (Edge.id _)
    (spacesEdgeOfHom (projection splitTower splitCone splitCone_isLimit
      splitTower_fibration splitTower_kan 1))
    (by rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.id_comp,
      Category.comp_id])
    hlocApex hlocStage

example (j : ℕ) : IsTerminal (predecessor j) :=
  predecessor_terminal j

end

end HigherToposTheory.Examples.HighlyConnectedPostnikovTowers

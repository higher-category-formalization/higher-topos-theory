module

public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.ConnectiveMorphisms
public import HigherToposTheory.Chapter6.EffectiveEpimorphismDescent
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter6.TruncatedMorphismDescent
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Gerbe cohomology classification infrastructure (HTT Remark 7.2.2.23, Lemma 7.2.2.25 & Theorem 7.2.2.26)

This module proves [HTT Remark 7.2.2.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=749)
(April 9, 2017 IAS edition, printed p. 731 / PDF p. 749) unconditionally and formalizes the
unconditional `∞`-topos and simplicial-homotopy core of
[HTT Lemma 7.2.2.25 and Theorem 7.2.2.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=751)
(printed pp. 733–735 / PDF pp. 751–753), honoring the source erratum and 3-way component
separation recorded on
[Hub #3662](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3662)
(by `Yonoha` in
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3662#issuecomment-7981120456`
and
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3662#issuecomment-8022075326`).

## Main results

1. **Truncation of maps into `(k + 1)`-truncated targets and universal `n`-gerbe membership**:
   - `isHomotopyTruncated_vertexFiber_of_succ`: for `k ≥ -1`, every strict vertex fiber of a Kan
     fibration `p : X ⟶ Y` from a `k`-truncated Kan complex `X` to a `(k + 1)`-truncated Kan
     complex `Y` is `k`-truncated.
   - `isTruncatedKanMap_of_isHomotopyTruncated_succ` and
     `isTruncatedMorphism_of_isTruncatedObject_succ`: for `k ≥ -1`, every morphism from a
     `k`-truncated object to a `(k + 1)`-truncated object in a quasicategory is `k`-truncated.
   - `isRelativeNGerbe_of_isEilenbergMacLaneObject`: every `(n + 1)`-Eilenberg–
     MacLane object `u : 1_X ⟶ K` in an `∞`-topos `X` is a relative `n`-gerbe (`n`-connective
     and `n`-truncated), discharging the universal-gerbe membership step of Theorem 7.2.2.26(2).
2. **Unbanded relative `n`-gerbes `Gerb_n(X) ⟶ X` (HTT Remark 7.2.2.23 — complete)**:
   - `IsRelativeNGerbe`, `isRelativeNGerbe_iff_isGerbe_overcategoryVertex`: identifies relative
     `n`-gerbe arrows `f : X ⟶ S` with `n`-gerbes in the slice `∞`-topos `X_{/S}` (HTT
     Definition 7.2.2.20 & Notation 7.2.2.22).
   - `relativeNGerbeArrows`, `isPullbackStableArrowClass_relativeNGerbeArrows`:
     relative `n`-gerbe arrows form a pullback-stable arrow class in every `∞`-topos.
   - `isCartesianFibration_relativeNGerbeFullTarget`,
     `isCartesianEdge_relativeNGerbeFullTarget_iff`: target evaluation on the full subcategory
     of `Fun(Δ¹, X)` spanned by relative `n`-gerbes is a Cartesian fibration whose Cartesian
     edges are the pullback squares (Corollary 2.4.7.12 & Lemma 6.1.1.1 steps of Remark 7.2.2.23).
   - `unbandedGerbes`, `mem_unbandedGerbes_zero`, `mem_unbandedGerbes_iff`,
     `unbandedGerbesTarget`, `isRightFibration_unbandedGerbesTarget`: restricting to pullback
     squares yields the right fibration `Gerb_n(X) ⟶ X` (HTT Remark 7.2.2.23, all `n : ℕ`,
     in particular `n ≥ 2`).
3. **Fibrations in groupoids and Theorem 7.2.2.26(1)–(2)**:
   - `FiberedInGroupoids`, `fiberedInGroupoids_iff_isRightFibration_nerveMap`: dual of HTT
     Proposition 2.1.1.3 characterizing ordinary functors whose nerve is a right fibration.
   - `bandedGerbesPullback`, `bandedGerbesTarget`,
     `isRightFibration_bandedGerbesTarget`: **HTT Theorem 7.2.2.26(1)** in full
     categorical generality — pulling back `Gerb_n(X) ⟶ N(B)` along any fibration in groupoids
     `φ : B_A ⥤ B` yields a right fibration `θ : Gerb^A_n(X) ⟶ X`.
   - `representableRightFibration_bandedGerbesTarget_of_isFinal`: representability
     receiver for **HTT Theorem 7.2.2.26(2)** via HTT Proposition 4.4.4.5
     (`representableRightFibration_tfae`).
4. **Lemma 7.2.2.25 fiberwise-equivalence reduction & component-summand restriction (Hub #3662)**:
   - `simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise`,
     `simplicialGeometricWeakEquivalences_of_kanFibration_over_trivialKanFibration`,
     `hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration`: the total-space
     equivalence diagram on printed p. 734 of Lemma 7.2.2.25.
   - `IsComponentSummand`, `fibration_componentSummand`,
     `simplicialGeometricWeakEquivalences_of_componentSummand_fiberwise`: restricting a Kan
     fibration `Z' ⟶ B''` to a union of path components `Z'' ⊆ Z'` preserves Kan fibrations and
     restricts vertex fibers to the corresponding component summands, avoiding the #3662
     misidentification of unrestricted `Z'` with `Map_{Gerb_n}(f, g)` or `Map_{Gerb^A_n}(f, g)`.
5. **Effective-epimorphism locality for pullback squares**:
   - `isIso_arrowTarget_of_effectiveEpimorphism_pullback`: direct receiver for detecting
     equivalences (and hence Cartesianness of vertical comparison arrows in Theorem 7.2.2.26(2))
     after pullback along an effective epimorphism cover.

## Remaining prerequisites for full promotion of rows 7.2.2.25 and 7.2.2.26

Ledger row `7.2.2.23` is promoted to `proved`. Ledger rows `7.2.2.25` and `7.2.2.26` remain
`planned` until:
- Proposition 7.2.2.12 (existence and classification of `K(A, n)` from `A ∈ Ab(Disc X)`),
- Notation 7.2.2.22 and the unnumbered prose following Remark 7.2.2.23 (the genuine relative band
  functor `χ : Gerb_n(X) → N(Band(X))`),
- Lemma 7.2.2.24 (fixed identity-band mapping-space equivalence, tracked separately by Hub #3682).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
    exists_edge_of_homotopyCategory_hom hasSimplicialHomotopyInverse_of_iso_square
    isIso_toKanHomotopyCategory_map_iff_of_kan kanComplex_pullback_of_rightFibrations
    kanComplex_standardPoint kanFibration_pullback_fst kanFibration_pullback_snd
    leftFibrations_iff_op_rightFibrations rightFibrations
    rightFibrations_iff_op_leftFibrations rightFibrations_le_innerFibrations
    toKanHomotopyCategory vertexFiberMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.GerbeCohomologyClassification

noncomputable section

/-! ## Section 1: Truncation of maps into `(k + 1)`-truncated targets -/

section TruncatedSucc

/-- Remove index `i` from a value `v ≠ i` in `Fin (n + 2)`. -/
private def finRemove {n : ℕ} (i v : Fin (n + 2)) (hne : v ≠ i) : Fin (n + 1) :=
  if h : v < i then v.castLT (by have := i.isLt; have : v.val < i.val := h; omega)
  else v.pred (by
    intro h0; apply hne; apply Fin.ext
    have : i.val ≤ v.val := not_lt.1 h
    simp only [h0, Fin.val_zero] at this ⊢; omega)

private theorem succAbove_finRemove {n : ℕ} (i v : Fin (n + 2)) (hne : v ≠ i) :
    i.succAbove (finRemove i v hne) = v := by
  unfold finRemove
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt]
    · ext; simp
    · exact Fin.lt_def.2 (by simpa using h)
  · rw [Fin.succAbove_of_le_castSucc]
    · exact Fin.succ_pred v _
    · rw [Fin.le_iff_val_le_val]
      have hlt : i.val < v.val := by
        have hle : i ≤ v := not_lt.1 h
        have hne' : i.val ≠ v.val := fun e ↦ hne (Fin.ext e.symm)
        exact lt_of_le_of_ne hle hne'
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega

private theorem finRemove_mono {n : ℕ} (i : Fin (n + 2)) {a b : Fin (n + 2)}
    (ha : a ≠ i) (hb : b ≠ i) (hab : a ≤ b) :
    finRemove i a ha ≤ finRemove i b hb := by
  rw [← Fin.succAbove_le_succAbove_iff (p := i), succAbove_finRemove, succAbove_finRemove]
  exact hab

/-- Glue compatible face maps `f : Fin (m + 3) → (Δ[m + 1] ⟶ Y)` on any subcomplex `S ⊆ Δ[m + 2]`
whose every simplex misses some index `i` satisfying `P i`. -/
private def subcomplexDescFaces {Y : SSet.{u}} {m : ℕ}
    (S : (Δ[m + 2] : SSet.{u}).Subcomplex) (P : Fin (m + 3) → Prop)
    (hcover : ∀ {n : ℕ} (x : (S : SSet.{u}) _⦋n⦌),
      ∃ i : Fin (m + 3), P i ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i)
    (f : Fin (m + 3) → ((Δ[m + 1] : SSet.{u}) ⟶ Y))
    (compat : ∀ (i j : Fin (m + 3)), P i → P j → ∀ (hij : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ f i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ f j) :
    (S : SSet.{u}) ⟶ Y := by
  let liftFace {n : ℕ} (x : (S : SSet.{u}) _⦋n⦌) (i : Fin (m + 3))
      (hi : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i) : (Δ[m + 1] : SSet.{u}) _⦋n⦌ :=
    stdSimplex.objMk
      { toFun := fun j ↦ finRemove i ((stdSimplex.asOrderHom x.val) j) (fun h ↦ hi ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono i _ _ ((stdSimplex.asOrderHom x.val).monotone h) }
  have hlift_δ : ∀ {n : ℕ} (x : (S : SSet.{u}) _⦋n⦌) (i : Fin (m + 3))
      (hi : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i),
      (stdSimplex.δ i).app (op ⦋n⦌) (liftFace x i hi) = x.val := by
    intro n x i hi
    apply stdSimplex.ext
    intro j
    exact succAbove_finRemove i ((stdSimplex.asOrderHom x.val) j) (fun h ↦ hi ⟨j, h⟩)
  have hcompat_eval : ∀ {n : ℕ} (x : (S : SSet.{u}) _⦋n⦌)
      (i₁ i₂ : Fin (m + 3)) (hp₁ : P i₁) (hp₂ : P i₂)
      (hi₁ : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i₁)
      (hi₂ : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i₂),
      (f i₁).app (op ⦋n⦌) (liftFace x i₁ hi₁) = (f i₂).app (op ⦋n⦌) (liftFace x i₂ hi₂) := by
    intro n x i₁ i₂ hp₁ hp₂ hi₁ hi₂
    suffices ∀ (a b : Fin (m + 3)) (hpa : P a) (hpb : P b) (hab : a < b)
        (ha : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = a)
        (hb : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = b),
        (f a).app (op ⦋n⦌) (liftFace x a ha) = (f b).app (op ⦋n⦌) (liftFace x b hb) by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact this i₁ i₂ hp₁ hp₂ hlt hi₁ hi₂
      · rfl
      · exact (this i₂ i₁ hp₂ hp₁ hgt hi₂ hi₁).symm
    intro a b hpa hpb hab ha hb
    let b' : Fin (m + 2) := b.pred (Fin.ne_zero_of_lt hab)
    let a' : Fin (m + 2) := a.castPred (Fin.ne_last_of_lt hab)
    have ha_ne_b : ∀ j, finRemove a ((stdSimplex.asOrderHom x.val) j) (fun h ↦ ha ⟨j, h⟩) ≠ b' := by
      intro j h
      have := congrArg a.succAbove h
      rw [succAbove_finRemove] at this
      have hab' : a.succAbove b' = b := by
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.succ_pred b _
        · rw [Fin.le_iff_val_le_val]
          simp only [Fin.val_castSucc, b', Fin.val_pred]
          have : a.val < b.val := hab
          omega
      rw [hab'] at this
      exact hb ⟨j, this⟩
    let z : (Δ[m] : SSet.{u}) _⦋n⦌ :=
      stdSimplex.objMk
        { toFun := fun j ↦ finRemove b' (finRemove a ((stdSimplex.asOrderHom x.val) j)
            (fun h ↦ ha ⟨j, h⟩)) (ha_ne_b j)
          monotone' := fun _ _ h ↦ finRemove_mono b' _ _
            (finRemove_mono a _ _ ((stdSimplex.asOrderHom x.val).monotone h)) }
    have hz1 : (stdSimplex.δ b').app (op ⦋n⦌) z = liftFace x a ha := by
      apply stdSimplex.ext
      intro j
      exact succAbove_finRemove b' _ (ha_ne_b j)
    have hz2 : (stdSimplex.δ a').app (op ⦋n⦌) z = liftFace x b hb := by
      apply stdSimplex.ext
      intro j
      apply Fin.succAbove_right_injective (p := b)
      have h1 : b.succAbove (((stdSimplex.δ a').app (op ⦋n⦌) z) j) =
          a.succAbove (b'.succAbove (z j)) := by
        have hδ := SimplexCategory.δ_comp_δ (n := m) (i := a') (j := b') (by
          rw [Fin.le_iff_val_le_val]
          simp only [a', b', Fin.coe_castPred, Fin.val_pred]
          have : a.val < b.val := hab
          omega)
        have ha' : a'.castSucc = a := Fin.castSucc_castPred a _
        have hb' : b'.succ = b := Fin.succ_pred b _
        rw [ha', hb'] at hδ
        exact congrArg (fun g : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ g.toOrderHom (z j)) hδ
      rw [h1]
      change a.succAbove (b'.succAbove (finRemove b' (finRemove a ((stdSimplex.asOrderHom x.val) j)
          (fun h ↦ ha ⟨j, h⟩)) (ha_ne_b j))) =
        b.succAbove (finRemove b ((stdSimplex.asOrderHom x.val) j) (fun h ↦ hb ⟨j, h⟩))
      rw [succAbove_finRemove, succAbove_finRemove, succAbove_finRemove]
    have hfac := ConcreteCategory.congr_hom (congr_app (compat a b hpa hpb hab) (op ⦋n⦌)) z
    change (f a).app (op ⦋n⦌) ((stdSimplex.δ b').app (op ⦋n⦌) z) =
      (f b).app (op ⦋n⦌) ((stdSimplex.δ a').app (op ⦋n⦌) z) at hfac
    rw [hz1, hz2] at hfac
    exact hfac
  refine
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        (f (hcover x).choose).app d (liftFace x (hcover x).choose (hcover x).choose_spec.2)
      naturality := fun {d₁ d₂} θ ↦ by
        rcases d₁ with ⟨⟨n₁⟩⟩
        rcases d₂ with ⟨⟨n₂⟩⟩
        ext x
        change (f (hcover ((S.toSSet.map θ) x)).choose).app (op ⦋n₂⦌)
            (liftFace ((S.toSSet.map θ) x) (hcover ((S.toSSet.map θ) x)).choose
              (hcover ((S.toSSet.map θ) x)).choose_spec.2) =
          Y.map θ ((f (hcover x).choose).app (op ⦋n₁⦌)
            (liftFace x (hcover x).choose (hcover x).choose_spec.2))
        let i := (hcover x).choose
        have hpi : P i := (hcover x).choose_spec.1
        have hi : ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := (hcover x).choose_spec.2
        have hi' : ¬ ∃ j, (stdSimplex.asOrderHom ((S.toSSet.map θ) x).val) j = i := by
          rintro ⟨j, hj⟩
          exact hi ⟨θ.unop.toOrderHom j, hj⟩
        have hnat := ConcreteCategory.congr_hom ((f i).naturality θ) (liftFace x i hi)
        dsimp only [types_comp_apply] at hnat
        have hmap : (Δ[m + 1] : SSet.{u}).map θ (liftFace x i hi) =
            liftFace ((S.toSSet.map θ) x) i hi' := by
          apply stdSimplex.ext
          intro j
          apply Fin.succAbove_right_injective (p := i)
          have hL : i.succAbove (((Δ[m + 1] : SSet.{u}).map θ (liftFace x i hi)) j) =
            ((stdSimplex.δ i).app (op ⦋n₂⦌)
              ((Δ[m + 1] : SSet.{u}).map θ (liftFace x i hi))) j := rfl
          have hnatδ := ConcreteCategory.congr_hom ((stdSimplex.δ i).naturality θ) (liftFace x i hi)
          dsimp only [types_comp_apply] at hnatδ
          rw [hL, hnatδ, hlift_δ]
          exact (succAbove_finRemove i _ (fun h ↦ hi' ⟨j, h⟩)).symm
        change _ = Y.map θ ((f i).app (op ⦋n₁⦌) (liftFace x i hi))
        rw [← hnat, hmap]
        exact (hcompat_eval ((S.toSSet.map θ) x) i (hcover ((S.toSSet.map θ) x)).choose hpi
          (hcover ((S.toSSet.map θ) x)).choose_spec.1 hi'
          (hcover ((S.toSSet.map θ) x)).choose_spec.2).symm }

private theorem subcomplexDescFaces_comp {Y : SSet.{u}} {m : ℕ}
    (S : (Δ[m + 2] : SSet.{u}).Subcomplex) (P : Fin (m + 3) → Prop)
    (hcover : ∀ {n : ℕ} (x : (S : SSet.{u}) _⦋n⦌),
      ∃ i : Fin (m + 3), P i ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i)
    (f : Fin (m + 3) → ((Δ[m + 1] : SSet.{u}) ⟶ Y))
    (compat : ∀ (i j : Fin (m + 3)), P i → P j → ∀ (hij : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ f i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ f j)
    (i : Fin (m + 3)) (hpi : P i)
    (g : (Δ[m + 1] : SSet.{u}) ⟶ S) (hg : g ≫ S.ι = stdSimplex.δ i) :
    g ≫ subcomplexDescFaces S P hcover f compat = f i := by
  ext d x
  rcases d with ⟨⟨n⟩⟩
  dsimp only [NatTrans.comp_app, types_comp_apply, subcomplexDescFaces]
  have hgv : (g.app (op ⦋n⦌) x).val = (stdSimplex.δ i).app (op ⦋n⦌) x := by
    change S.ι.app (op ⦋n⦌) (g.app (op ⦋n⦌) x) = (stdSimplex.δ i).app (op ⦋n⦌) x
    exact ConcreteCategory.congr_hom (congr_app hg (op ⦋n⦌)) x
  have hi : ¬ ∃ j, (stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j = i := by
    rintro ⟨j, hj⟩
    rw [hgv] at hj
    exact Fin.succAbove_ne i ((stdSimplex.asOrderHom x) j) hj
  let k := (hcover (g.app (op ⦋n⦌) x)).choose
  have hpk : P k := (hcover (g.app (op ⦋n⦌) x)).choose_spec.1
  have hk : ¬ ∃ j, (stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j = k :=
    (hcover (g.app (op ⦋n⦌) x)).choose_spec.2
  have hlift_eq : (stdSimplex.objMk
      { toFun := fun j ↦ finRemove i ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
          (fun h ↦ hi ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono i _ _
          ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val).monotone h) } :
      (Δ[m + 1] : SSet.{u}) _⦋n⦌) = x := by
    apply stdSimplex.ext
    intro j
    apply Fin.succAbove_right_injective (p := i)
    change i.succAbove (finRemove i ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
        (fun h ↦ hi ⟨j, h⟩)) =
      (stdSimplex.asOrderHom ((stdSimplex.δ i).app (op ⦋n⦌) x)) j
    rw [succAbove_finRemove, hgv]
  suffices ∀ (a b : Fin (m + 3)) (hpa : P a) (hpb : P b) (hab : a < b)
      (ha : ¬ ∃ j, (stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j = a)
      (hb : ¬ ∃ j, (stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j = b),
      (f a).app (op ⦋n⦌) (stdSimplex.objMk
        { toFun := fun j ↦ finRemove a ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
            (fun h ↦ ha ⟨j, h⟩)
          monotone' := fun _ _ h ↦ finRemove_mono a _ _
            ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val).monotone h) }) =
      (f b).app (op ⦋n⦌) (stdSimplex.objMk
        { toFun := fun j ↦ finRemove b ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
            (fun h ↦ hb ⟨j, h⟩)
          monotone' := fun _ _ h ↦ finRemove_mono b _ _
            ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val).monotone h) }) by
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · exact (this k i hpk hpi hlt hk hi).trans (congrArg ((f i).app (op ⦋n⦌)) hlift_eq)
    · exact congrArg ((f k).app (op ⦋n⦌)) hlift_eq
    · exact (this i k hpi hpk hgt hi hk).symm.trans (congrArg ((f i).app (op ⦋n⦌)) hlift_eq)
  intro a b hpa hpb hab ha hb
  let b' : Fin (m + 2) := b.pred (Fin.ne_zero_of_lt hab)
  let a' : Fin (m + 2) := a.castPred (Fin.ne_last_of_lt hab)
  have ha_ne_b : ∀ j, finRemove a ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
      (fun h ↦ ha ⟨j, h⟩) ≠ b' := by
    intro j h
    have := congrArg a.succAbove h
    rw [succAbove_finRemove] at this
    have hab' : a.succAbove b' = b := by
      rw [Fin.succAbove_of_le_castSucc]
      · exact Fin.succ_pred b _
      · rw [Fin.le_iff_val_le_val]
        simp only [Fin.val_castSucc, b', Fin.val_pred]
        have : a.val < b.val := hab
        omega
    rw [hab'] at this
    exact hb ⟨j, this⟩
  let z : (Δ[m] : SSet.{u}) _⦋n⦌ :=
    stdSimplex.objMk
      { toFun := fun j ↦ finRemove b' (finRemove a ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
          (fun h ↦ ha ⟨j, h⟩)) (ha_ne_b j)
        monotone' := fun _ _ h ↦ finRemove_mono b' _ _
          (finRemove_mono a _ _ ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val).monotone h)) }
  have hz1 : (stdSimplex.δ b').app (op ⦋n⦌) z = stdSimplex.objMk
      { toFun := fun j ↦ finRemove a ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
          (fun h ↦ ha ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono a _ _
          ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val).monotone h) } := by
    apply stdSimplex.ext
    intro j
    exact succAbove_finRemove b' _ (ha_ne_b j)
  have hz2 : (stdSimplex.δ a').app (op ⦋n⦌) z = stdSimplex.objMk
      { toFun := fun j ↦ finRemove b ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
          (fun h ↦ hb ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono b _ _
          ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val).monotone h) } := by
    apply stdSimplex.ext
    intro j
    apply Fin.succAbove_right_injective (p := b)
    have h1 : b.succAbove (((stdSimplex.δ a').app (op ⦋n⦌) z) j) =
        a.succAbove (b'.succAbove (z j)) := by
      have hδ := SimplexCategory.δ_comp_δ (n := m) (i := a') (j := b') (by
        rw [Fin.le_iff_val_le_val]
        simp only [a', b', Fin.coe_castPred, Fin.val_pred]
        have : a.val < b.val := hab
        omega)
      have ha' : a'.castSucc = a := Fin.castSucc_castPred a _
      have hb' : b'.succ = b := Fin.succ_pred b _
      rw [ha', hb'] at hδ
      exact congrArg (fun q : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ q.toOrderHom (z j)) hδ
    rw [h1]
    change a.succAbove (b'.succAbove (finRemove b'
        (finRemove a ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j) (fun h ↦ ha ⟨j, h⟩))
        (ha_ne_b j))) =
      b.succAbove (finRemove b ((stdSimplex.asOrderHom (g.app (op ⦋n⦌) x).val) j)
        (fun h ↦ hb ⟨j, h⟩))
    rw [succAbove_finRemove, succAbove_finRemove, succAbove_finRemove]
  have hfac := ConcreteCategory.congr_hom (congr_app (compat a b hpa hpb hab) (op ⦋n⦌)) z
  change (f a).app (op ⦋n⦌) ((stdSimplex.δ b').app (op ⦋n⦌) z) = (f b).app (op ⦋n⦌) ((stdSimplex.δ a').app (op ⦋n⦌) z) at hfac
  rw [hz1, hz2] at hfac
  exact hfac

/-- For `k ≥ -1`, a Kan fibration `p : X ⟶ Y` from a `k`-truncated Kan complex `X` to a
`(k + 1)`-truncated Kan complex `Y` has the right lifting property against every boundary inclusion
`∂Δ[m] ↪ Δ[m]` with `m > k + 1`. -/
theorem hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated_succ
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p]
    {k : ℤ} (hk : -1 ≤ k) (hX : IsHomotopyTruncated k X) (hY : IsHomotopyTruncated (k + 1) Y)
    (m : ℕ) (hm : k + 1 < (m : ℤ)) : HasLiftingProperty (boundary m).ι p := by
  cases m with
  | zero => omega
  | succ r =>
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨β, hβ⟩ := hX.exists_simplex_extension (r + 1) hm a
    have hβp : (boundary (r + 1)).ι ≫ (β ≫ p) = (boundary (r + 1)).ι ≫ b := by
      rw [← Category.assoc, hβ, sq.w]
    have hface_eq (i : Fin (r + 2)) : stdSimplex.δ i ≫ (β ≫ p) = stdSimplex.δ i ≫ b := by
      have := congrArg (boundary.ι i ≫ ·) hβp
      simpa only [← Category.assoc, boundary.ι_ι] using this
    let fY : Fin (r + 3) → ((Δ[r + 1] : SSet.{u}) ⟶ Y) := fun i ↦
      Fin.cases b (fun i' ↦ Fin.cases (β ≫ p)
        (fun j ↦ stdSimplex.σ (0 : Fin (r + 1)) ≫ stdSimplex.δ j.succ ≫ (β ≫ p)) i') i
    have hδ₀σ₀ : stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.σ (0 : Fin (r + 1)) = 𝟙 _ := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin (r + 1)).castSucc) ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin (r + 1))) = 𝟙 _
      rw [← stdSimplex.map_comp, SimplexCategory.δ_comp_σ_self]
      exact stdSimplex.map_id ⦋r⦌
    have hδ₁σ₀ : stdSimplex.δ (1 : Fin (r + 2)) ≫ stdSimplex.σ (0 : Fin (r + 1)) = 𝟙 _ := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin (r + 1)).succ) ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin (r + 1))) = 𝟙 _
      rw [← stdSimplex.map_comp, SimplexCategory.δ_comp_σ_succ]
      exact stdSimplex.map_id ⦋r⦌
    have hδσ : ∀ {d : ℕ} (c : Fin (d + 1)),
        stdSimplex.δ (n := d + 1) c.succ.succ ≫ stdSimplex.σ (n := d + 1) (0 : Fin (d + 2)) =
          stdSimplex.σ (n := d) (0 : Fin (d + 1)) ≫ stdSimplex.δ (n := d) c.succ := by
      intro d c
      have h := SimplexCategory.δ_comp_σ_of_gt (n := d) (i := c.succ) (j := (0 : Fin (d + 1)))
        (by rw [Fin.castSucc_zero]; exact Fin.pos_iff_ne_zero.2 (Fin.succ_ne_zero c))
      change stdSimplex.map (SimplexCategory.δ c.succ.succ) ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin (d + 1)).castSucc) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin (d + 1))) ≫
          stdSimplex.map (SimplexCategory.δ c.succ)
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp, h]
    have compatY : ∀ (i j : Fin (r + 3)), True → True → ∀ (hij : i < j),
        stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ fY i =
          stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ fY j := by
      intro i j _ _ hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (Fin.not_lt_zero _ hij).elim
        · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
          · exact (hface_eq 0).symm
          · change stdSimplex.δ j''.succ ≫ b =
              stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.σ (0 : Fin (r + 1)) ≫
                stdSimplex.δ j''.succ ≫ (β ≫ p)
            rw [← Category.assoc (stdSimplex.δ 0), hδ₀σ₀, Category.id_comp, hface_eq]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (Fin.not_lt_zero _ hij).elim
        · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
            · exact (lt_irrefl _ hij).elim
            · change stdSimplex.δ j''.succ ≫ (β ≫ p) =
                stdSimplex.δ (1 : Fin (r + 2)) ≫ stdSimplex.σ (0 : Fin (r + 1)) ≫
                  stdSimplex.δ j''.succ ≫ (β ≫ p)
              rw [← Category.assoc (stdSimplex.δ 1), hδ₁σ₀, Category.id_comp]
          · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
            · have : (i''.succ.succ : ℕ) < (0 : Fin (r + 2)).succ := hij
              simp at this
            · cases r with
              | zero =>
                have h1 := i''.isLt; have h2 := j''.isLt
                have h3 : i''.val < j''.val := by
                  have : (i''.succ.succ : ℕ) < j''.succ.succ := hij
                  simp only [Fin.val_succ] at this
                  omega
                omega
              | succ r' =>
                have hij'' : i'' < j'' := by
                  rw [Fin.lt_def]
                  have : (i''.succ.succ : ℕ) < j''.succ.succ := hij
                  simp only [Fin.val_succ] at this
                  omega
                let j₀ : Fin (r' + 1) := j''.pred (Fin.ne_zero_of_lt hij'')
                let i₀ : Fin (r' + 1) := i''.castPred (Fin.ne_last_of_lt hij'')
                have hle : i₀ ≤ j₀ := by
                  rw [Fin.le_iff_val_le_val]
                  simp only [i₀, j₀, Fin.coe_castPred, Fin.val_pred]
                  have : i''.val < j''.val := hij''
                  omega
                have hj_eq : j''.succ.succ.pred (Fin.ne_zero_of_lt hij) = j₀.succ.succ := by
                  ext; simp [j₀]
                have hi_eq : i''.succ.succ.castPred (Fin.ne_last_of_lt hij) = i₀.succ.succ := by
                  ext; simp [i₀]
                change stdSimplex.δ (j''.succ.succ.pred (Fin.ne_zero_of_lt hij)) ≫
                    stdSimplex.σ (0 : Fin (r' + 2)) ≫ stdSimplex.δ i''.succ ≫ (β ≫ p) =
                  stdSimplex.δ (i''.succ.succ.castPred (Fin.ne_last_of_lt hij)) ≫
                    stdSimplex.σ (0 : Fin (r' + 2)) ≫ stdSimplex.δ j''.succ ≫ (β ≫ p)
                rw [hj_eq, hi_eq, ← Category.assoc (stdSimplex.δ j₀.succ.succ), hδσ j₀,
                  ← Category.assoc (stdSimplex.δ i₀.succ.succ), hδσ i₀,
                  Category.assoc (stdSimplex.σ 0), Category.assoc (stdSimplex.σ 0),
                  ← Category.assoc (stdSimplex.δ j₀.succ), ← Category.assoc (stdSimplex.δ i₀.succ)]
                have hdd : stdSimplex.δ j₀.succ ≫ stdSimplex.δ i''.succ =
                    stdSimplex.δ i₀.succ ≫ stdSimplex.δ j₀.succ.succ := by
                  have h1 := SimplexCategory.δ_comp_δ (n := r') (i := i₀.succ) (j := j₀.succ)
                    (Fin.succ_le_succ_iff.2 hle)
                  have hi_cast : i₀.succ.castSucc = i''.succ := by apply Fin.ext; simp [i₀]
                  rw [hi_cast] at h1
                  exact (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map h1.symm).trans
                    (stdSimplex.map_comp _ _))
                have hj_succ : j₀.succ.succ = j''.succ := by ext; simp [j₀]
                rw [← hj_succ, hdd]
    have hcovBdry : ∀ {n : ℕ} (x : (∂Δ[r + 2] : SSet.{u}) _⦋n⦌),
        ∃ i : Fin (r + 3), True ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x ↦ by
      obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.prop
      exact ⟨i, trivial, hi⟩
    let g : (∂Δ[r + 2] : SSet.{u}) ⟶ Y :=
      subcomplexDescFaces (boundary (r + 2)) (fun _ ↦ True) hcovBdry fY compatY
    have hg_face (i : Fin (r + 3)) : boundary.ι i ≫ g = fY i :=
      subcomplexDescFaces_comp _ _ hcovBdry fY compatY i trivial (boundary.ι i) (boundary.ι_ι i)
    obtain ⟨w, hw⟩ := hY.exists_simplex_extension (r + 2) (by omega) g
    let fX : Fin (r + 3) → ((Δ[r + 1] : SSet.{u}) ⟶ X) := fun i ↦
      Fin.cases β (fun i' ↦ Fin.cases β
        (fun j ↦ stdSimplex.σ (0 : Fin (r + 1)) ≫ stdSimplex.δ j.succ ≫ β) i') i
    have hX_face (i : Fin (r + 3)) (hi : i ≠ 0) :
        fX i ≫ p = stdSimplex.δ i ≫ w := by
      have hgw : stdSimplex.δ i ≫ w = fY i := by
        rw [← boundary.ι_ι, Category.assoc, hw, hg_face]
      rw [hgw]
      refine Fin.cases (fun h ↦ (h rfl).elim) (fun i' _ ↦
        Fin.cases rfl (fun j ↦ by simp [fX, fY, Category.assoc]) i') i hi
    have hcompatX : ∀ (i j : Fin (r + 3)), i ≠ 0 → j ≠ 0 → ∀ (hij : i < j),
        stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ fX i =
          stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ fX j := by
      intro i j hi _ hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact (hi rfl).elim
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (Fin.not_lt_zero _ hij).elim
        · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
            · exact (lt_irrefl _ hij).elim
            · change stdSimplex.δ j''.succ ≫ β =
                stdSimplex.δ (1 : Fin (r + 2)) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ j''.succ ≫ β
              rw [← Category.assoc (stdSimplex.δ 1), hδ₁σ₀, Category.id_comp]
          · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
            · have : (i''.succ.succ : ℕ) < (0 : Fin (r + 2)).succ := hij
              simp at this
            · cases r with
              | zero =>
                have h1 := i''.isLt; have h2 := j''.isLt
                have h3 : i''.val < j''.val := by
                  have : (i''.succ.succ : ℕ) < j''.succ.succ := hij
                  simp only [Fin.val_succ] at this
                  omega
                omega
              | succ r' =>
                have hij'' : i'' < j'' := by
                  rw [Fin.lt_def]
                  have : (i''.succ.succ : ℕ) < j''.succ.succ := hij
                  simp only [Fin.val_succ] at this
                  omega
                let j₀ : Fin (r' + 1) := j''.pred (Fin.ne_zero_of_lt hij'')
                let i₀ : Fin (r' + 1) := i''.castPred (Fin.ne_last_of_lt hij'')
                have hle : i₀ ≤ j₀ := by
                  rw [Fin.le_iff_val_le_val]
                  simp only [i₀, j₀, Fin.coe_castPred, Fin.val_pred]
                  have : i''.val < j''.val := hij''
                  omega
                have hj_eq : j''.succ.succ.pred (Fin.ne_zero_of_lt hij) = j₀.succ.succ := by
                  ext; simp [j₀]
                have hi_eq : i''.succ.succ.castPred (Fin.ne_last_of_lt hij) = i₀.succ.succ := by
                  ext; simp [i₀]
                change stdSimplex.δ (j''.succ.succ.pred (Fin.ne_zero_of_lt hij)) ≫
                    stdSimplex.σ (0 : Fin (r' + 2)) ≫ stdSimplex.δ i''.succ ≫ β =
                  stdSimplex.δ (i''.succ.succ.castPred (Fin.ne_last_of_lt hij)) ≫
                    stdSimplex.σ (0 : Fin (r' + 2)) ≫ stdSimplex.δ j''.succ ≫ β
                rw [hj_eq, hi_eq, ← Category.assoc (stdSimplex.δ j₀.succ.succ), hδσ j₀,
                  ← Category.assoc (stdSimplex.δ i₀.succ.succ), hδσ i₀,
                  Category.assoc (stdSimplex.σ 0), Category.assoc (stdSimplex.σ 0),
                  ← Category.assoc (stdSimplex.δ j₀.succ), ← Category.assoc (stdSimplex.δ i₀.succ)]
                have hdd : stdSimplex.δ j₀.succ ≫ stdSimplex.δ i''.succ =
                    stdSimplex.δ i₀.succ ≫ stdSimplex.δ j₀.succ.succ := by
                  have h1 := SimplexCategory.δ_comp_δ (n := r') (i := i₀.succ) (j := j₀.succ)
                    (Fin.succ_le_succ_iff.2 hle)
                  have hi_cast : i₀.succ.castSucc = i''.succ := by apply Fin.ext; simp [i₀]
                  rw [hi_cast] at h1
                  exact (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map h1.symm).trans
                    (stdSimplex.map_comp _ _))
                have hj_succ : j₀.succ.succ = j''.succ := by ext; simp [j₀]
                rw [← hj_succ, hdd]
    have hcovHorn : ∀ {n : ℕ} (x : (Λ[r + 2, 0] : SSet.{u}) _⦋n⦌),
        ∃ i : Fin (r + 3), i ≠ 0 ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x ↦ by
      obtain ⟨i, hi, hnot⟩ := (mem_horn_iff_notMem_range x.val (0 : Fin (r + 3))).1 x.prop
      exact ⟨i, hi, fun ⟨j, hj⟩ ↦ hnot ⟨j, hj⟩⟩
    let hHorn : (Λ[r + 2, 0] : SSet.{u}) ⟶ X :=
      subcomplexDescFaces (horn (r + 2) 0) (fun i ↦ i ≠ 0) hcovHorn fX hcompatX
    have hHorn_face (i : Fin (r + 3)) (hi : i ≠ 0) : horn.ι (0 : Fin (r + 3)) i hi ≫ hHorn = fX i :=
      subcomplexDescFaces_comp _ _ hcovHorn fX hcompatX i hi
        (horn.ι (0 : Fin (r + 3)) i hi) (horn.ι_ι (0 : Fin (r + 3)) i hi)
    have hsqHorn : hHorn ≫ p = (horn (r + 2) 0).ι ≫ w := by
      ext d x
      obtain ⟨i, hi, hmiss⟩ := hcovHorn x
      let y : (Δ[r + 1] : SSet.{u}).obj d :=
        stdSimplex.objMk
          { toFun := fun j ↦ finRemove i ((stdSimplex.asOrderHom x.val) j) (fun h ↦ hmiss ⟨j, h⟩)
            monotone' := fun _ _ h ↦ finRemove_mono i _ _
              ((stdSimplex.asOrderHom x.val).monotone h) }
      have hy : (horn.ι (0 : Fin (r + 3)) i hi).app d y = x := by
        apply Subtype.ext
        change (stdSimplex.δ i).app d y = x.val
        apply stdSimplex.ext
        intro j
        exact succAbove_finRemove i ((stdSimplex.asOrderHom x.val) j) (fun h ↦ hmiss ⟨j, h⟩)
      rw [← hy]
      have h1 := ConcreteCategory.congr_hom (congr_app (hHorn_face i hi) d) y
      have h2 := ConcreteCategory.congr_hom (congr_app (hX_face i hi) d) y
      have h3 := ConcreteCategory.congr_hom (congr_app (horn.ι_ι (0 : Fin (r + 3)) i hi) d) y
      dsimp only [NatTrans.comp_app, types_comp_apply] at h1 h2 h3
      change p.app d (hHorn.app d ((horn.ι (0 : Fin (r + 3)) i hi).app d y)) =
        w.app d ((horn (r + 2) 0).ι.app d ((horn.ι (0 : Fin (r + 3)) i hi).app d y))
      rw [h1, h2, h3]
    have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
    have hlift : HasLiftingProperty (horn (r + 2) 0).ι p :=
      hp _ (by
        simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
        exact ⟨r + 1, MorphismProperty.ofHoms.mk 0⟩)
    obtain ⟨W⟩ := (hlift.sq_hasLift ⟨hsqHorn⟩).exists_lift
    refine CommSq.HasLift.mk' ⟨stdSimplex.δ (0 : Fin (r + 3)) ≫ W.l, ?_, ?_⟩
    · apply boundary.hom_ext
      intro i
      have hWface (j : Fin (r + 3)) (hj : j ≠ 0) : stdSimplex.δ j ≫ W.l = fX j := by
        rw [← horn.ι_ι (0 : Fin (r + 3)) j hj, Category.assoc, W.fac_left, hHorn_face j hj]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hδ00 : stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.δ (0 : Fin (r + 3)) =
            stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.δ (1 : Fin (r + 3)) := by
          have := SimplexCategory.δ_comp_δ (n := r) (i := (0 : Fin (r + 2))) (j := 0) le_rfl
          exact (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map this.symm).trans
            (stdSimplex.map_comp _ _))
        rw [← Category.assoc, boundary.ι_ι, ← Category.assoc, hδ00, Category.assoc,
          hWface 1 (by simp)]
        change stdSimplex.δ (0 : Fin (r + 2)) ≫ β = boundary.ι (0 : Fin (r + 2)) ≫ a
        rw [← boundary.ι_ι, Category.assoc, hβ]
      · have hδj0 : stdSimplex.δ j.succ ≫ stdSimplex.δ (0 : Fin (r + 3)) =
            stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.δ j.succ.succ := by
          have := SimplexCategory.δ_comp_δ (n := r) (i := (0 : Fin (r + 2))) (j := j.succ)
            (Fin.zero_le _)
          exact (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map this.symm).trans
            (stdSimplex.map_comp _ _))
        rw [← Category.assoc, boundary.ι_ι, ← Category.assoc, hδj0, Category.assoc,
          hWface j.succ.succ (Fin.succ_ne_zero _)]
        change stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.σ (0 : Fin (r + 1)) ≫
            stdSimplex.δ j.succ ≫ β = boundary.ι j.succ ≫ a
        rw [← Category.assoc (stdSimplex.δ 0), hδ₀σ₀, Category.id_comp, ← boundary.ι_ι,
          Category.assoc, hβ]
    · rw [Category.assoc, W.fac_right, ← boundary.ι_ι (0 : Fin (r + 3)), Category.assoc, hw,
        hg_face]
      rfl

/-- For `k ≥ -1`, every strict vertex fiber of a Kan fibration `p : X ⟶ Y` from a `k`-truncated
Kan complex `X` to a `(k + 1)`-truncated Kan complex `Y` is `k`-truncated. -/
theorem isHomotopyTruncated_vertexFiber_of_succ
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p]
    {k : ℤ} (hk : -1 ≤ k) (hX : IsHomotopyTruncated k X) (hY : IsHomotopyTruncated (k + 1) Y)
    (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    IsHomotopyTruncated k (pullback p v) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : Fibration (pullback.snd p v) := kanFibration_pullback_snd p v
  have : (pullback p v).KanComplex := isFibrant_of_fibration (pullback.snd p v)
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  have hlp : HasLiftingProperty (boundary m).ι p :=
    hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated_succ p hk hX hY m hm
  have sq : CommSq (a ≫ pullback.fst p v) (boundary m).ι p
      (stdSimplex.isTerminalObj₀.from Δ[m] ≫ v) :=
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (a ≫ pullback.snd p v)
        ((boundary m).ι ≫ stdSimplex.isTerminalObj₀.from Δ[m]), Category.assoc]⟩
  obtain ⟨l⟩ := (hlp.sq_hasLift sq).exists_lift
  refine ⟨pullback.lift l.l (stdSimplex.isTerminalObj₀.from Δ[m]) l.fac_right, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, l.fac_left]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For `k ≥ -1`, every map of Kan complexes from a `k`-truncated Kan complex to a
`(k + 1)`-truncated Kan complex is a `k`-truncated Kan map. -/
theorem isTruncatedKanMap_of_isHomotopyTruncated_succ
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {k : ℤ} (hk : -1 ≤ k) (hX : IsHomotopyTruncated k X) (hY : IsHomotopyTruncated (k + 1) Y)
    (g : X ⟶ Y) : IsTruncatedKanMap k g := by
  intro R y
  have : R.obj.KanComplex := isFibrant_of_fibration R.p
  have hRE : IsHomotopyTruncated k R.obj :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence R.hasSimplicialHomotopyInverse k).1
      hX
  exact isHomotopyTruncated_vertexFiber_of_succ R.p hk hRE hY (SSet.const y)

/-- For `k ≥ -1`, every morphism from a `k`-truncated object to a `(k + 1)`-truncated object in
an `∞`-category is `k`-truncated. In particular, every morphism from a final object to an
`(n + 1)`-truncated object is `n`-truncated (generalizing `isTruncatedMorphism_neg_one_of_isFinal`
and supplying the truncation step of HTT Theorem 7.2.2.26(2)). -/
theorem isTruncatedMorphism_of_isTruncatedObject_succ
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ} (hk : -1 ≤ k) {x y : C _⦋0⦌}
    (hx : IsTruncatedObject k x) (hy : IsTruncatedObject (k + 1) y) (f : Edge x y) :
    IsTruncatedMorphism k f := by
  intro e
  have : (LeanFormalizations.Quasicategories.rightMappingSpace e x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e x
  have : (LeanFormalizations.Quasicategories.rightMappingSpace e y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e y
  have hex : IsHomotopyTruncated k (LeanFormalizations.Quasicategories.rightMappingSpace e x) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso e x).hom) k).1 (hx e)
  have hey : IsHomotopyTruncated (k + 1)
      (LeanFormalizations.Quasicategories.rightMappingSpace e y) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso e y).hom) (k + 1)).1
      (hy e)
  exact isTruncatedKanMap_of_isHomotopyTruncated_succ hk hex hey _

/-- Every morphism from a final object to an `(n + 1)`-truncated object in an `∞`-category is
`n`-truncated (for any `n : ℕ`). -/
theorem isTruncatedMorphism_of_isFinal_of_isTruncatedObject_succ
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) {t y : C _⦋0⦌}
    (ht : IsFinal C t) (hy : IsTruncatedObject ((n : ℤ) + 1) y) (u : Edge t y) :
    IsTruncatedMorphism (n : ℤ) u :=
  isTruncatedMorphism_of_isTruncatedObject_succ (by omega)
    (((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega)) hy u

end TruncatedSucc

/-! ## Section 2: Unbanded relative `n`-gerbes `Gerb_n(X) ⟶ X` (HTT 7.2.2.22–23 & 7.2.2.26(2)) -/

section UnbandedGerbes

/-- A morphism `f : Δ[1] ⟶ X` in a quasicategory is a relative `n`-gerbe (HTT Definition 7.2.2.20
in the slice over its target) if it is both `n`-connective and `n`-truncated. -/
@[expose] def IsRelativeNGerbe {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (f : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) (Edge.mk' (SSet.yonedaEquiv f)) ∧
    IsTruncatedMorphism (n : ℤ) (Edge.mk' (SSet.yonedaEquiv f))

/-- In an `∞`-topos `X`, a morphism `f : Δ[1] ⟶ X` satisfies `IsRelativeNGerbe n f` if and only if
it is an `n`-gerbe in the slice `∞`-topos `X_{/S}` (HTT Definition 7.2.2.20 & Notation 7.2.2.22). -/
theorem isRelativeNGerbe_iff_isGerbe_overcategoryVertex
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (n : ℕ) (f : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    IsRelativeNGerbe n f ↔
      LowDegreeNonabelianCohomologyDim.IsGerbe n
        (overcategoryVertex (Edge.mk' (SSet.yonedaEquiv f))) := by
  rw [IsRelativeNGerbe, LowDegreeNonabelianCohomologyDim.isGerbe_overcategoryVertex_iff hX,
    and_comm]

/-- The class of relative `n`-gerbe arrows in `X`. -/
@[expose] def relativeNGerbeArrows (X : SSet.{u}) [X.Quasicategory] (n : ℕ) :
    Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  {f | IsRelativeNGerbe n f}

/-- The unbanded `n`-gerbe subcategory `Gerb_n(X) ⊆ Fun(Δ¹, X)` (HTT Notation 7.2.2.22):
relative `n`-gerbes and pullback squares between them. -/
@[expose] def unbandedGerbes (X : SSet.{u}) [X.Quasicategory] (n : ℕ) :
    (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u}).Subcomplex :=
  arrowClassPullbackSubcategory (relativeNGerbeArrows X n)

/-- The target projection `Gerb_n(X) ⟶ X` (HTT Remark 7.2.2.23). -/
@[expose] def unbandedGerbesTarget (X : SSet.{u}) [X.Quasicategory] (n : ℕ) :
    (unbandedGerbes X n : SSet.{u}) ⟶ X :=
  arrowClassPullbackTarget (relativeNGerbeArrows X n)

private theorem yonedaEquiv_δ_comp_eq_app {A : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ F) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 - i)) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  fin_cases i
  · change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm 0
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]

private theorem isTruncatedMorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x₁ y₁ x₂ y₂ : C _⦋0⦌} {e₁ : Edge x₁ y₁} {e₂ : Edge x₂ y₂} (h : e₁.edge = e₂.edge) :
    IsTruncatedMorphism k e₁ ↔ IsTruncatedMorphism k e₂ := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg _ h).trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg _ h).trans e₂.tgt_eq)
  subst hx; subst hy
  rw [Edge.ext h]

private theorem δ_yonedaEquiv_eq_app {A : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    A.δ i (SSet.yonedaEquiv F) = F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 - i)) := by
  have hnat := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ i).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have h1 : A.δ i (SSet.yonedaEquiv F) = SSet.yonedaEquiv (stdSimplex.δ i ≫ F) := by
    rw [SSet.yonedaEquiv_comp]
    exact hnat.symm
  exact h1.trans (yonedaEquiv_δ_comp_eq_app F i)

private theorem isSquareWithSides_uncurry {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsSquareWithSides (uncurry F)
      (arrowVertexEdge (((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv F)))
      ((Edge.mk' (SSet.yonedaEquiv F)).map (arrowEndpoint C 0))
      ((Edge.mk' (SSet.yonedaEquiv F)).map (arrowEndpoint C 1))
      (arrowVertexEdge (((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv F))) := by
  have hsrc_eq : (((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv F)) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
    δ_yonedaEquiv_eq_app F 1
  have htgt_eq : (((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv F)) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
    δ_yonedaEquiv_eq_app F 0
  have hside (i : Fin 2) :
      SSet.yonedaEquiv.symm
          (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry F := by
    rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
    have hv : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ F := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        uncurry (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) = _
    rw [hv, uncurry_natural_left, ← Category.assoc]
    rfl
  have hhoriz (i : Fin 2) :
      SSet.yonedaEquiv.symm ((Edge.mk' (SSet.yonedaEquiv F)).map (arrowEndpoint C i)).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry F := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    exact comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) F
  refine ⟨?_, hhoriz 0, hhoriz 1, ?_⟩
  · rw [hsrc_eq]; exact hside 0
  · rw [htgt_eq]; exact hside 1

/-- **Pullback stability of relative `n`-gerbes**: in any `∞`-topos `X`, the class of relative
`n`-gerbe arrows (`n`-connective and `n`-truncated morphisms) is stable under pullbacks. -/
theorem isPullbackStableArrowClass_relativeNGerbeArrows
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) :
    IsPullbackStableArrowClass (relativeNGerbeArrows X n) := by
  intro F hlim hf
  have hpb : IsPullbackSquare (uncurry F) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hlim)
  have hsrc_eq : (((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 1 (SSet.yonedaEquiv F)) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
    δ_yonedaEquiv_eq_app F 1
  have htgt_eq : (((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 0 (SSet.yonedaEquiv F)) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
    δ_yonedaEquiv_eq_app F 0
  have hEdgeEq (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) :
      (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv X v))).edge = (arrowVertexEdge v).edge := by
    rw [Edge.mk'_edge, arrowVertexEdge_edge_eq]
  rw [relativeNGerbeArrows, Set.mem_ofPred_eq, IsRelativeNGerbe, yonedaEquiv_δ_comp_eq_app] at hf ⊢
  change IsNConnective _ (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv X
      (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))) ∧
    IsTruncatedMorphism _ (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv X
      (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))) at hf
  change IsNConnective _ (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv X
      (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))) ∧
    IsTruncatedMorphism _ (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv X
      (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))))
  refine ⟨?_, ?_⟩
  · have hconn_tgt : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ))
        (arrowVertexEdge (((ihom (Δ[1] : SSet.{u + 1})).obj X).δ 0 (SSet.yonedaEquiv F))) := by
      rw [htgt_eq]
      exact (isNConnective_iff_of_edge_eq (hEdgeEq _) _).1 hf.1
    have hconn_src := (hX.isNConnective_of_isPullbackSquare hpb (isSquareWithSides_uncurry F)
      ((n : WithTop ℕ) : WithBot (WithTop ℕ))).1 hconn_tgt
    rw [hsrc_eq] at hconn_src
    exact (isNConnective_iff_of_edge_eq (hEdgeEq _) _).2 hconn_src
  · have htr_tgt : IsTruncatedMorphism (n : ℤ)
        (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
      (isTruncatedMorphism_iff_of_edge_eq (hEdgeEq _)).1 hf.2
    exact (isTruncatedMorphism_iff_of_edge_eq (hEdgeEq _)).2
      (hlim.isTruncatedMorphism_of_pullback htr_tgt)

private theorem hasCospanLimits_of_isInfinityTopos
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ X, ∃ c, IsInfinityLimit p c := fun p ↦ by
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  exact (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)

/-- Target evaluation on the full subcategory of `Fun(Δ¹, X)` spanned by relative `n`-gerbes is a
Cartesian fibration (Corollary 2.4.7.12 & Lemma 6.1.1.1 step of HTT Remark 7.2.2.23). -/
theorem isCartesianFibration_relativeNGerbeFullTarget
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) :
    IsCartesianFibration (arrowClassTarget (relativeNGerbeArrows X n)) :=
  isCartesianFibration_arrowClassTarget
    (isPullbackStableArrowClass_relativeNGerbeArrows hX n)
    (hasCospanLimits_of_isInfinityTopos hX)

/-- The Cartesian edges of target evaluation on relative `n`-gerbes are precisely the pullback
squares in `X` (Lemma 6.1.1.1 step of HTT Remark 7.2.2.23). -/
theorem isCartesianEdge_relativeNGerbeFullTarget_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ arrowClassFullSubcategory (relativeNGerbeArrows X n)) :
    IsCartesianEdge (arrowClassTarget (relativeNGerbeArrows X n)) e ↔
      IsLimitDiagram (arrowCoherentSquare
        (e ≫ (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι)) :=
  isCartesianEdge_arrowClassTarget_iff
    (isPullbackStableArrowClass_relativeNGerbeArrows hX n)
    (hasCospanLimits_of_isInfinityTopos hX) e

/-- Every vertex of the full subcategory of relative `n`-gerbes belongs to `Gerb_n(X)`. -/
theorem mem_unbandedGerbes_zero
    {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    (v : (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u + 1}) _⦋0⦌) :
    v ∈ (unbandedGerbes X n).obj (op ⦋0⦌) := by
  have := arrowClassTarget_innerFibration (relativeNGerbeArrows X n)
  intro a
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact isPCartesianEdge_const _ _

/-- A simplex of the full subcategory of relative `n`-gerbes belongs to `Gerb_n(X)` if and only if
each of its edges is a pullback square in `X` (HTT Notation 7.2.2.22 & Remark 7.2.2.23). -/
theorem mem_unbandedGerbes_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {m : ℕ} (s : (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u + 1}) _⦋m⦌) :
    s ∈ (unbandedGerbes X n).obj (op ⦋m⦌) ↔
      ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ Δ[m],
        IsLimitDiagram (arrowCoherentSquare
          (a ≫ SSet.yonedaEquiv.symm s ≫
            (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι)) :=
  mem_arrowClassPullbackSubcategory_iff
    (isPullbackStableArrowClass_relativeNGerbeArrows hX n)
    (hasCospanLimits_of_isInfinityTopos hX) s

/-- **HTT Remark 7.2.2.23**: for every `∞`-topos `X` and `n : ℕ` (in particular `n ≥ 2`), the
target projection `Gerb_n(X) ⟶ X` from the subcategory of relative `n`-gerbes and pullback squares
is a right fibration. -/
theorem isRightFibration_unbandedGerbesTarget
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) :
    IsRightFibration (unbandedGerbesTarget X n) :=
  isRightFibration_arrowClassPullbackTarget
    (isPullbackStableArrowClass_relativeNGerbeArrows hX n)
    (hasCospanLimits_of_isInfinityTopos hX)

/-- **Universal `n`-gerbe step of HTT Theorem 7.2.2.26(2)**: for every `∞`-topos `X`, every
`n : ℕ`, and every `(n + 1)`-Eilenberg–MacLane object `u : t ⟶ K` (so `t` is final and `K` is
`(n + 1)`-truncated and `(n + 1)`-connective), the morphism `u` is both `n`-connective and
`n`-truncated, hence a relative `n`-gerbe in `X/K` (i.e. an object of `Gerb_n(X)` over `K`). -/
theorem isRelativeNGerbe_of_isEilenbergMacLaneObject
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {t K : X _⦋0⦌} (u : Edge t K)
    (hu : IsEilenbergMacLaneObject (n + 1) (arrowVertexOfEdge u)) :
    IsRelativeNGerbe n (SSet.yonedaEquiv.symm u.edge) := by
  rw [isEilenbergMacLaneObject_arrowVertexOfEdge_iff] at hu
  obtain ⟨ht, hKtrunc, hKconn⟩ := hu
  rw [IsRelativeNGerbe]
  have hedge : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge))).edge = u.edge := by
    simp
  refine ⟨(isNConnective_iff_of_edge_eq hedge _).2 ?_,
    (isTruncatedMorphism_iff_of_edge_eq hedge).2 ?_⟩
  · have hterm : Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
      ((isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
    obtain ⟨q, hq⟩ := exists_edge_of_homotopyCategory_hom (hterm.some.from (HomotopyCategory.mk K))
    have hq_conn : IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) q :=
      (isNConnectiveObject_iff ht q).1 hKconn
    have hsec : homMk u ≫ homMk q = 𝟙 (HomotopyCategory.mk t) :=
      hterm.some.hom_ext _ _
    have hsucc : Order.succ ((n : WithTop ℕ) : WithBot (WithTop ℕ)) =
        (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      rw [WithBot.orderSucc_coe]
      congr 1
      exact Order.succ_eq_of_covBy (WithTop.coe_covBy_coe.2 (Order.covBy_succ n))
    exact (hX.isNConnective_iff_of_section hsec ((n : WithTop ℕ) : WithBot (WithTop ℕ))).1
      (hsucc ▸ hq_conn)
  · exact isTruncatedMorphism_of_isFinal_of_isTruncatedObject_succ n ht
      (by exact_mod_cast hKtrunc) u

end UnbandedGerbes

/-! ## Section 3: Fibrations in groupoids & HTT Theorem 7.2.2.26(1)–(2) -/

section BandedGerbes

/-- An ordinary functor `F : C ⥤ D` is *fibered in groupoids* if `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is cofibered
in groupoids (dual of HTT Definition 2.1.1.1). -/
@[expose] def FiberedInGroupoids {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : Prop :=
  CofiberedInGroupoids F.op

/-- **Dual of HTT Proposition 2.1.1.3**: an ordinary functor `F : C ⥤ D` is fibered in groupoids
if and only if its nerve map `nerveMap F : nerve C ⟶ nerve D` is a right fibration. -/
theorem fiberedInGroupoids_iff_isRightFibration_nerveMap
    {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    FiberedInGroupoids F ↔ IsRightFibration (nerveMap F) := by
  rw [FiberedInGroupoids, cofiberedInGroupoids_iff_isLeftFibration_nerveMap,
    isLeftFibration_iff_leftFibrations, isRightFibration_iff_rightFibrations,
    rightFibrations_iff_op_leftFibrations]
  let e : CategoryTheory.Arrow.mk (nerveMap F.op) ≅
      CategoryTheory.Arrow.mk (SSet.opFunctor.map (nerveMap F)) :=
    CategoryTheory.Arrow.isoMk (nerveOpIso C) (nerveOpIso D) (nerveMap_op_comp_nerveOpIso_hom F).symm
  exact LeanFormalizations.Quasicategories.leftFibrations.arrow_mk_iso_iff e

/-- The pullback `Gerb^A_n(X) := Gerb_n(X) ×_{N(B)} N(B_A)` (HTT Remark 7.2.2.23, printed p. 732)
associated to a band functor `χ : Gerb_n(X) ⟶ N(B)` and a functor `φ : B_A ⥤ B`. -/
abbrev bandedGerbesPullback {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) : SSet.{u + 1} :=
  pullback χ (nerveMap φ)

/-- The composite projection `θ : Gerb^A_n(X) ⟶ Gerb_n(X) ⟶ X` of HTT Theorem 7.2.2.26(1). -/
@[expose] def bandedGerbesTarget {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) :
    bandedGerbesPullback n χ φ ⟶ X :=
  pullback.fst χ (nerveMap φ) ≫ unbandedGerbesTarget X n

/-- **HTT Theorem 7.2.2.26(1)**: for every `∞`-topos `X`, every `n : ℕ`, every ordinary functor
`φ : B_A ⥤ B` fibered in groupoids (`FiberedInGroupoids φ`), and every band functor
`χ : Gerb_n(X) ⟶ N(B)`, the composite projection `θ : Gerb^A_n(X) ⟶ X` is a right fibration. -/
theorem isRightFibration_bandedGerbesTarget
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B)
    (hφ : FiberedInGroupoids φ) :
    IsRightFibration (bandedGerbesTarget n χ φ) := by
  have hnerve : rightFibrations (nerveMap φ) :=
    (isRightFibration_iff_rightFibrations _).1
      ((fiberedInGroupoids_iff_isRightFibration_nerveMap φ).1 hφ)
  have hfst : rightFibrations (pullback.fst χ (nerveMap φ)) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback χ (nerveMap φ)).flip hnerve
  have htgt : rightFibrations (unbandedGerbesTarget X n) :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_unbandedGerbesTarget hX n)
  exact (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.comp_mem _ _ hfst htgt)

/-- **Representability receiver for HTT Theorem 7.2.2.26(2)**: if `θ : Gerb^A_n(X) ⟶ X` has a
final vertex `u` (i.e., `SimplicialMap.IsHFinal u`, equivalently `IsFinal _ u`), then `θ` is
representable by `θ(u)` in the sense of HTT Proposition 4.4.4.5: for any spaces-valued classifier
`b : X ⟶ spaces.op` with contravariant equivalence `f : Over.mk θ ⟶ rightFibrationClassifierPullback b`,
the representing map induced by `u` is an equivalence on every object of `X` and the inclusion
`{u} ↪ Gerb^A_n(X)` is a contravariant equivalence over `X`. -/
theorem representableRightFibration_bandedGerbesTarget_of_isFinal
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B)
    (hφ : FiberedInGroupoids φ)
    (u : (bandedGerbesPullback n χ φ) _⦋0⦌)
    (hu : SimplicialMap.IsHFinal u)
    (b : X ⟶ spaces.{u}.op)
    (f : Over.mk (bandedGerbesTarget n χ φ) ⟶ rightFibrationClassifierPullback b)
    (hf : contravariantHEquivalences X f) :
    (∀ s : X _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (rightFibrationClassifierRepresentingMap u f s))) ∧
      contravariantHEquivalences X (rightFibrationPointInclusion (bandedGerbesTarget n χ φ) u) := by
  have hθ : rightFibrations (bandedGerbesTarget n χ φ) :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_bandedGerbesTarget hX n χ φ hφ)
  have htfae := representableRightFibration_tfae (bandedGerbesTarget n χ φ) hθ u b f hf
  exact ⟨(htfae.out 1 2).2 hu, (htfae.out 2 3).1 hu⟩

end BandedGerbes

/-! ## Section 4: Lemma 7.2.2.25 fiberwise-equivalence reduction & component summands (#3662) -/

section FiberwiseEquivalence

/-- Every Kan fibration is a right fibration. -/
theorem rightFibrations_of_fibration {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    rightFibrations p := by
  rintro _ _ _ @⟨n, k, hk⟩
  exact (HomotopicalAlgebra.fibration_iff p).1 inferInstance _
    (by
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
      exact ⟨n, MorphismProperty.ofHoms.mk k⟩)

/-- A map of right fibrations over any base that induces simplicial homotopy equivalences on all
strict vertex fibers is a weak homotopy equivalence of total simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise
    {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : RightFibrationPointwiseEquivalence f) :
    simplicialGeometricWeakEquivalences f.left :=
  simplicialGeometricWeakEquivalences_of_contravariantHEquivalences f
    (contravariantHEquivalences_of_rightFibrationPointwiseEquivalence f hp hq hf)

/-- **HTT Lemma 7.2.2.25 fiberwise comparison diagram (printed p. 734)**: given a commutative square
```
  Z'' --θ--> Z
   |         |
  ψ''        ψ
   v         v
  B'' --q--> B
```
where `ψ''` and `ψ` are Kan fibrations, `q` is a trivial Kan fibration, and for every vertex
`b : Δ[0] ⟶ B''` the induced map on strict vertex fibers `pullback ψ'' b ⟶ pullback ψ (b ≫ q)`
has a simplicial homotopy inverse, then `θ : Z'' ⟶ Z` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_kanFibration_over_trivialKanFibration
    {Z'' Z B'' B : SSet.{u}} (θ : Z'' ⟶ Z) (ψ'' : Z'' ⟶ B'') (ψ : Z ⟶ B) (q : B'' ⟶ B)
    (hsq : θ ≫ ψ = ψ'' ≫ q) [Fibration ψ''] [Fibration ψ]
    (hq : trivialKanFibrations q)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B'',
      HasSimplicialHomotopyInverse
        (pullback.lift (pullback.fst ψ'' b ≫ θ) (pullback.snd ψ'' b)
          (by rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc]) :
          pullback ψ'' b ⟶ pullback ψ (b ≫ q))) :
    simplicialGeometricWeakEquivalences θ := by
  let Zq := pullback ψ q
  let ψq : Zq ⟶ B'' := pullback.snd ψ q
  let q' : Zq ⟶ Z := pullback.fst ψ q
  have hpb : IsPullback q' ψq ψ q := IsPullback.of_hasPullback ψ q
  have hψq_rf : rightFibrations ψq :=
    rightFibrations.of_isPullback hpb (rightFibrations_of_fibration ψ)
  have hq'_triv : trivialKanFibrations q' :=
    trivialKanFibrations.of_isPullback hpb.flip hq
  let θ' : Over.mk ψ'' ⟶ Over.mk ψq :=
    Over.homMk (pullback.lift θ ψ'' hsq) (pullback.lift_snd θ ψ'' hsq)
  have hθ_fac : θ'.left ≫ q' = θ := pullback.lift_fst θ ψ'' hsq
  have hpt : RightFibrationPointwiseEquivalence θ' := by
    intro b
    let e : pullback ψq b ≅ pullback ψ (b ≫ q) :=
      (IsPullback.of_hasPullback ψq b).paste_horiz hpb |>.isoPullback
    have hcomp : vertexFiberMap ψ'' ψq θ'.left θ'.w b ≫ e.hom =
        pullback.lift (pullback.fst ψ'' b ≫ θ) (pullback.snd ψ'' b)
          (by rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc]) := by
      apply pullback.hom_ext
      · simp [vertexFiberMap, e, Category.assoc, hθ_fac]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback (Over.mk ψ'').hom b).KanComplex :=
      kanComplex_pullback_of_rightFibrations ψ'' (rightFibrations_of_fibration ψ'') b
    have : (pullback (Over.mk ψq).hom b).KanComplex :=
      kanComplex_pullback_of_rightFibrations ψq hψq_rf b
    have : (pullback ψ (b ≫ q)).KanComplex :=
      kanComplex_pullback_of_rightFibrations ψ (rightFibrations_of_fibration ψ) (b ≫ q)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.inv
      (by rw [Category.id_comp, ← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl)
      (hfib b)
  have hθ'_weq : simplicialGeometricWeakEquivalences θ'.left :=
    simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise θ'
      (rightFibrations_of_fibration ψ'') hψq_rf hpt
  rw [← hθ_fac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hθ'_weq
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hq'_triv)

/-- When the bases `B''` and `B` are Kan complexes (as in the mapping-space bases of HTT
Lemma 7.2.2.25), the total map `θ : Z'' ⟶ Z` admits an actual simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration
    {Z'' Z B'' B : SSet.{u}} [B''.KanComplex] [B.KanComplex]
    (θ : Z'' ⟶ Z) (ψ'' : Z'' ⟶ B'') (ψ : Z ⟶ B) (q : B'' ⟶ B)
    (hsq : θ ≫ ψ = ψ'' ≫ q) [Fibration ψ''] [Fibration ψ]
    (hq : trivialKanFibrations q)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B'',
      HasSimplicialHomotopyInverse
        (pullback.lift (pullback.fst ψ'' b ≫ θ) (pullback.snd ψ'' b)
          (by rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc]) :
          pullback ψ'' b ⟶ pullback ψ (b ≫ q))) :
    HasSimplicialHomotopyInverse θ := by
  have : Z''.KanComplex := isFibrant_of_fibration ψ''
  have : Z.KanComplex := isFibrant_of_fibration ψ
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan θ).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences θ
      (simplicialGeometricWeakEquivalences_of_kanFibration_over_trivialKanFibration
        θ ψ'' ψ q hsq hq hfib))

/-- A subcomplex `S : Z.Subcomplex` is a *component summand* (union of connected components) if a
simplex of `Z` belongs to `S` whenever any one of its vertices belongs to `S` — equivalently, `S`
is closed under `1`-simplices and full on its vertices. -/
structure IsComponentSummand {Z : SSet.{u}} (S : Z.Subcomplex) : Prop where
  mem_of_vertex : ∀ {n : ℕ} (σ : Z _⦋n⦌) (v : Fin (n + 1)),
    (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op σ) ∈ S.obj (op ⦋0⦌) → σ ∈ S.obj (op ⦋n⦌)

/-- Restricting a Kan fibration `ψ' : Z' ⟶ B''` to a component summand `Z'' ⊆ Z'` yields a Kan
fibration `Z'' ⟶ B''`. This is the exact summand restriction needed in the proof of HTT
Lemma 7.2.2.25 after Hub #3662's separation of ambient `Z'`, unbanded `Gerb_n`, and identity-band
`Z''`. -/
theorem fibration_componentSummand {Z' B'' : SSet.{u}} (ψ' : Z' ⟶ B'') [Fibration ψ']
    (Z'' : Z'.Subcomplex) (hZ'' : IsComponentSummand Z'') :
    Fibration (Z''.ι ≫ ψ') := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  rcases h with ⟨n, ⟨i⟩⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hlift := (HomotopicalAlgebra.fibration_iff ψ').1 inferInstance (horn (n + 1) i).ι
    (by
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
      exact ⟨n, MorphismProperty.ofHoms.mk i⟩)
  obtain ⟨l⟩ := (hlift.sq_hasLift (f := a ≫ Z''.ι) (g := b)
    ⟨by rw [Category.assoc]; exact sq.w⟩).exists_lift
  have hrange : Subcomplex.range l.l ≤ Z'' := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    let v : Fin (n + 2) := i
    have hv_mem : (stdSimplex.obj₀Equiv.symm v : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
        (horn (n + 1) i).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      let j : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else 0
      have hji : j ≠ i := by
        dsimp only [j]
        split_ifs with h
        · subst h; intro h1; exact Nat.one_ne_zero (congrArg Fin.val h1)
        · exact Ne.symm h
      refine ⟨j, hji, ?_⟩
      rintro ⟨k, hk⟩
      exact hji hk.symm
    let v' : (horn (n + 1) i : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm v, hv_mem⟩
    have hv_eq : Z'.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ v).op (SSet.yonedaEquiv l.l) =
        (a.app (op ⦋0⦌) v').val := by
      have hfac := ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) v'
      change l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v) = (a.app (op ⦋0⦌) v').val at hfac
      rw [← hfac]
      have hnat := ConcreteCategory.congr_hom
        (l.l.naturality (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ v).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
      dsimp only [types_comp_apply] at hnat
      exact hnat.symm
    have hmem0 : Z'.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ v).op (SSet.yonedaEquiv l.l) ∈
        Z''.obj (op ⦋0⦌) := hv_eq ▸ (a.app (op ⦋0⦌) v').property
    exact hZ''.mem_of_vertex (SSet.yonedaEquiv l.l) v hmem0
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hrange, ?_, ?_⟩
  · apply (cancel_mono Z''.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]

/-- **Hub #3662-compliant Lemma 7.2.2.25 summand-restriction criterion**: given a Kan fibration
`ψ' : Z' ⟶ B''` (the ambient mapping space), a component summand `Z'' ⊆ Z'` (such as the
identity-band summand `Map_{Gerb^A_n}(f, g)`), a Kan fibration `ψ : Z ⟶ B`, a trivial Kan
fibration `q : B'' ⟶ B`, and a map `θ' : Z' ⟶ Z` over `q`, if the restriction `θ'' := Z''.ι ≫ θ'`
induces homotopy equivalences on all strict vertex fibers `pullback (Z''.ι ≫ ψ') b ⟶ pullback ψ (b ≫ q)`,
then `θ'' : Z'' ⟶ Z` is a weak homotopy equivalence (without requiring `θ'` on all of `Z'` to be
a fiberwise equivalence). -/
theorem simplicialGeometricWeakEquivalences_of_componentSummand_fiberwise
    {Z' Z B'' B : SSet.{u}} (θ' : Z' ⟶ Z) (ψ' : Z' ⟶ B'') (ψ : Z ⟶ B) (q : B'' ⟶ B)
    (hsq : θ' ≫ ψ = ψ' ≫ q) [Fibration ψ'] [Fibration ψ]
    (hq : trivialKanFibrations q)
    (Z'' : Z'.Subcomplex) (hZ'' : IsComponentSummand Z'')
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B'',
      HasSimplicialHomotopyInverse
        (pullback.lift (pullback.fst (Z''.ι ≫ ψ') b ≫ (Z''.ι ≫ θ'))
          (pullback.snd (Z''.ι ≫ ψ') b)
          (by
            rw [Category.assoc, Category.assoc, hsq, ← Category.assoc Z''.ι,
              ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc]) :
          pullback (Z''.ι ≫ ψ') b ⟶ pullback ψ (b ≫ q))) :
    simplicialGeometricWeakEquivalences (Z''.ι ≫ θ') := by
  have : Fibration (Z''.ι ≫ ψ') := fibration_componentSummand ψ' Z'' hZ''
  exact simplicialGeometricWeakEquivalences_of_kanFibration_over_trivialKanFibration
    (Z''.ι ≫ θ') (Z''.ι ≫ ψ') ψ q (by rw [Category.assoc, hsq, ← Category.assoc]) hq hfib

end FiberwiseEquivalence

/-! ## Section 5: Effective-epimorphism locality receiver (Theorem 7.2.2.26(2)) -/

section LocalityReceiver

/-- **Effective-epimorphism detection of equivalences in an `∞`-topos** (used in the Čech
locality step of HTT Theorem 7.2.2.26(2) per Hub `#3662#issuecomment-8022075326`): if a pullback
square `s : Δ[1] ⟶ Fun(Δ¹, X)` has an effective epimorphism base cover and its pulled-back
vertical arrow is an equivalence, then the target vertical arrow is an equivalence. -/
theorem isIso_arrowTarget_of_effectiveEpimorphism_pullback
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hs : IsLimitDiagram (arrowCoherentSquare s))
    (hCover : HasEffectiveCechNerve (s ≫ arrowEndpoint X 1))
    (hIso : IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))) :
    IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :=
  isIso_of_effectiveEpimorphism_pullback
    (hX.connectivityAmbient.hasUniversalColimitsOfShape)
    (fun d ↦ hX.connectivityAmbient.exists_isInfinityColimit d)
    s hs hCover hIso

end LocalityReceiver

end

end HigherToposTheory.GerbeCohomologyClassification

module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.CoherentBoundaryImage
import HigherToposTheory.Chapter1.CoherentBoundaryPaths
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.LeftFibrationTransport
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.NCategoryCharacterizations
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.TruncatedKanCubeExtensions
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.FinalVertices
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import LeanFormalizations.Quasicategories.StandardSimplexCylinderCollapse
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Truncated objects of ∞-categories

[HTT §5.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=511) (April 9, 2017 edition,
printed pp. 493–494, PDF pp. 511–512): Definition 5.5.6.1, Notation 5.5.6.2, Lemma 5.5.6.3,
Proposition 5.5.6.5, Remark 5.5.6.6, and Remark 5.5.6.7.

## Main results

* **Definition 5.5.6.1** (`IsTruncatedObject`, `IsDiscreteObject`, `truncatedObjects`):
  an object `c` of an ∞-category `C` is `k`-truncated (`k ≥ -2`) when every right mapping space
  `Hom^R_C(d, c)` is `k`-truncated (`IsHomotopyTruncated k (rightMappingSpace d c)`). For
  `k = -2` this agrees with final objects (`isTruncatedObject_neg_two_iff_isFinal`,
  `isTruncatedObject_neg_two_iff_isHFinal`). The `0`-truncated objects are the discrete objects,
  and `τ≤k C` (`truncatedObjects k C`) is the full subcategory spanned by `k`-truncated objects.
* **Notation 5.5.6.2** (`discreteObjectsCategory`,
  `isCategoricalEquivalence_truncatedObjects_zero_nerveUnit`): the ordinary category `Disc(C)` is
  the homotopy category of `τ≤0 C`, and the nerve-adjunction unit
  `τ≤0 C ⟶ nerve (Disc(C))` is a categorical equivalence (via Propositions 2.3.4.18 and 2.3.4.5).
* **Lemma 5.5.6.3** (`isTruncatedObject_iff_exists_boundary_extension`): for `k ≥ -2`, an object
  `c` of an ∞-category `C` is `k`-truncated if and only if for every `n ≥ k + 3` and every map
  `f : ∂Δ[n] ⟶ C` sending the final vertex of `Δ[n]` to `c`, `f` extends to `Δ[n] ⟶ C`.
* **Proposition 5.5.6.5** (`IsLimitDiagram.isTruncatedObject`,
  `IsLimitDiagram.range_le_truncatedObjects`, `IsLimitDiagram.isLimitDiagram_truncatedObjects`):
  for any ∞-category `C` and `k ≥ -2`, the full subcategory `τ≤k C ⊆ C` is stable under all limits
  which exist in `C`. We prove this directly without Yoneda or presentability, by proving that
  Kan fibrations between `k`-truncated Kan complexes have the right lifting property against
  `∂Δ[m] ↪ Δ[m]` for all `m > k + 1`, deducing closure under pullbacks along Kan fibrations,
  arbitrary products, and sequential Kan-fibration towers, and applying skeletal induction to
  strict overcategory fibers `C_{/p} ×_C {d}`.
* **Remark 5.5.6.6** (`IsCocartesianFibration.isTruncatedObject_of_fiber_and_base`): for a
  coCartesian fibration `p : C ⟶ D` of ∞-categories, if `c` is `k`-truncated in the fiber
  `C_{p(c)}` and `p(c)` is `k`-truncated in `D`, then `c` is `k`-truncated in `C`.
* **Remark 5.5.6.7** (`IsCocartesianFibration.isTruncatedObject_of_correspondence_target`,
  `IsCocartesianFibration.isTruncatedObject_in_sourceFiber_of_cartesianEdge`,
  `IsCocartesianFibration.isTruncatedObject_in_total_of_cartesianEdge`): for a coCartesian
  correspondence `p : M ⟶ Δ[1]`, if `d ∈ M₁` is `k`-truncated in `M₁` (`k ≥ -2`), then `d` is
  `k`-truncated in `M`; if `e : c ⟶ d` is a `p`-Cartesian edge with `c ∈ M₀`, then `c` is
  `k`-truncated in `M₀` (and also in `M` when `k ≥ -1`; for `k = -2`, `Hom^R_M(d, c)` is empty
  and hence not contractible).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal boundaryLastVertex
  hasSimplicialHomotopyInverse_of_iso_square isIso_toKanHomotopyCategory_map_iff_of_kan
  kanComplex_standardPoint leftAnodyneExtensions leftAnodyneExtensions_initialEndpoint
  leftAnodyneExtensions_initialVertex leftAnodyneExtensions_simplicialJoinInl_point
  leftMappingSpace leftMappingSpaceOpIso leftMappingSpaceToCylinderFiber
  leftMappingSpace_kanComplex cylinderMappingFiber_kanComplex
  hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber opHornIso quasicategory_op
  rightFibrations_iff_op_leftFibrations rlp_monomorphisms_of_fibration_of_homotopyInverse
  standardSimplexCylinderCollapse standardSimplexCylinderCollapse_endpoints toKanHomotopyCategory)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Kan fibration truncation lemmas -/

private theorem anodyneExtensions_δ_one :
    anodyneExtensions (stdSimplex.δ.{u} (1 : Fin 2)) :=
  LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne

private theorem anodyneExtensions_δ_zero :
    anodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
  intro X Y p hp
  have hfib : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
  have h1 : HasLiftingProperty (horn.{u} 1 1).ι p :=
    ((SSet.modelCategoryQuillen.fibration_iff p).1 hfib) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J 1 1)
  have h10 : Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2)) = horn.{u} 1 1 := by
    ext ⟨⟨m⟩⟩ x
    simp only [Subfunctor.range_obj, Set.mem_range, mem_horn_iff_notMem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨0, by decide, ?_⟩
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne (0 : Fin 2) (y j) hj
    · rintro ⟨i, hi, hne⟩
      have hi0 : i = 0 := by fin_cases i <;> simp_all
      subst hi0
      refine ⟨stdSimplex.isTerminalObj₀.from _ |>.app _ x, ?_⟩
      apply stdSimplex.ext
      intro j
      have hlt := (x j).isLt
      have hne0 : x j ≠ 0 := fun h ↦ hne ⟨j, h⟩
      have hx1 : x j = 1 := Fin.ext (by omega)
      rw [hx1]
      rfl
  let l : (Δ[0] : SSet.{u}) ⟶ (horn.{u} 1 1 : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (le_of_eq h10)
  have hl_ι : l ≫ (horn.{u} 1 1).ι = stdSimplex.δ (0 : Fin 2) := Subcomplex.lift_ι _ _
  let r : (horn.{u} 1 1 : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have hlr : l ≫ r = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hrl : r ≫ l = 𝟙 _ := (cancel_mono (horn.{u} 1 1).ι).1 (by
    rw [Category.assoc, hl_ι, Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    obtain ⟨i, hi, hne⟩ := (mem_horn_iff_notMem_range x.val 1).1 x.prop
    have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst hi0
    have hlt := (x.val j).isLt
    have hne0 : x.val j ≠ 0 := fun h ↦ hne ⟨j, h⟩
    have hne0' : (x.val j).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    exact (Fin.ext (by omega) : (1 : Fin 2) = x.val j))
  let e : (Δ[0] : SSet.{u}) ≅ (horn.{u} 1 1 : SSet.{u}) :=
    { hom := l, inv := r, hom_inv_id := hlr, inv_hom_id := hrl }
  have hiso : Arrow.mk (horn.{u} 1 1).ι ≅ Arrow.mk (stdSimplex.δ.{u} (0 : Fin 2)) :=
    Arrow.isoMk e.symm (Iso.refl _) (by change e.inv ≫ stdSimplex.δ 0 = (horn 1 1).ι ≫ 𝟙 _; rw [Category.comp_id, ← hl_ι, ← Category.assoc, e.inv_hom_id, Category.id_comp])
  exact (HasLiftingProperty.iff_of_arrow_iso_left hiso p).1 h1

/-- Truncation of a Kan complex is monotone in the truncation level `k`. -/
theorem IsHomotopyTruncated.mono {X : SSet.{u}} [X.KanComplex] {k l : ℤ}
    (hkl : k ≤ l) (h : IsHomotopyTruncated k X) : IsHomotopyTruncated l X := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension] at h ⊢
  intro m hm a
  exact h m (by omega) a

/-- Every terminal simplicial set is `k`-truncated for every `k : ℤ`. -/
theorem isHomotopyTruncated_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (k : ℤ) :
    IsHomotopyTruncated k X := by
  let e : X ≅ (Δ[0] : SSet.{u}) := hX.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hKan : X.KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact isFibrant_of_fibration e.hom
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m _ a
  exact ⟨hX.from _, hX.hom_ext _ _⟩

/-- The point `Δ[0]` is `k`-truncated for every `k : ℤ`. -/
theorem isHomotopyTruncated_stdSimplex_zero (k : ℤ) :
    IsHomotopyTruncated k (Δ[0] : SSet.{u}) :=
  isHomotopyTruncated_of_isTerminal stdSimplex.isTerminalObj₀ k

/-- An empty Kan complex is `k`-truncated for every `k ≥ -1`. -/
theorem isHomotopyTruncated_of_isEmpty {X : SSet.{u}} [X.KanComplex] [IsEmpty (X _⦋0⦌)]
    {k : ℤ} (hk : -1 ≤ k) : IsHomotopyTruncated k X := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  cases m with
  | zero => omega
  | succ r =>
    exact (IsEmpty.false (a.app (op ⦋0⦌) (boundaryLastVertex r))).elim

/-- Remove index `i` from a value `v ≠ i` in `Fin (n + 2)`. -/
private def finRemove {n : ℕ} (i v : Fin (n + 2)) (hne : v ≠ i) : Fin (n + 1) :=
  if h : v < i then v.castLT (by have := i.isLt; have : v.val < i.val := h; omega)
  else v.pred (by intro h0; apply hne; apply Fin.ext; have : i.val ≤ v.val := not_lt.1 h; simp only [h0, Fin.val_zero] at this ⊢; omega)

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
        omega
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega

private theorem finRemove_succAbove {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    finRemove i (i.succAbove x) (Fin.succAbove_ne i x) = x :=
  Fin.succAbove_right_injective (succAbove_finRemove i (i.succAbove x) (Fin.succAbove_ne i x))

private theorem finRemove_mono {n : ℕ} (i : Fin (n + 2)) {u v : Fin (n + 2)}
    (hu : u ≠ i) (hv : v ≠ i) (huv : u ≤ v) :
    finRemove i u hu ≤ finRemove i v hv := by
  by_contra hlt
  have hlt' : finRemove i v hv < finRemove i u hu := not_le.1 hlt
  have h1 := Fin.succAbove_lt_succAbove_iff (p := i) |>.2 hlt'
  rw [succAbove_finRemove, succAbove_finRemove] at h1
  exact not_lt.2 huv h1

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
      rcases lt_trichotomy i₁ i₂ with h | rfl | h
      · exact this i₁ i₂ hp₁ hp₂ h hi₁ hi₂
      · rfl
      · exact (this i₂ i₁ hp₂ hp₁ h hi₂ hi₁).symm
    intro a b hpa hpb hab ha hb
    let b' : Fin (m + 2) := b.pred (Fin.ne_zero_of_lt hab)
    let a' : Fin (m + 2) := a.castPred (Fin.ne_last_of_lt hab)
    have h1 : ¬ ∃ j, (stdSimplex.asOrderHom (liftFace x a ha)) j = b' := by
      rintro ⟨j, hj⟩
      have hsub := congrArg (· j) (hlift_δ x a ha)
      change a.succAbove ((stdSimplex.asOrderHom (liftFace x a ha)) j) =
        (stdSimplex.asOrderHom x.val) j at hsub
      rw [hj, Fin.succAbove_of_le_castSucc] at hsub
      · exact hb ⟨j, hsub.symm.trans (Fin.succ_pred b _)⟩
      · rw [Fin.le_iff_val_le_val]
        have habv : a.val < b.val := hab
        simp only [Fin.val_castSucc, b', Fin.val_pred]
        omega
    let z : (Δ[m] : SSet.{u}) _⦋n⦌ := stdSimplex.objMk
      { toFun := fun j ↦ finRemove b' ((stdSimplex.asOrderHom (liftFace x a ha)) j)
          (fun h ↦ h1 ⟨j, h⟩)
        monotone' := fun _ _ h ↦
          finRemove_mono b' _ _ ((stdSimplex.asOrderHom (liftFace x a ha)).monotone h) }
    have hz1 : (stdSimplex.δ b').app (op ⦋n⦌) z = liftFace x a ha := by
      apply stdSimplex.ext; intro j
      exact succAbove_finRemove b' _ (fun h ↦ h1 ⟨j, h⟩)
    have hz2 : (stdSimplex.δ a').app (op ⦋n⦌) z = liftFace x b hb := by
      apply stdSimplex.ext; intro j
      apply Fin.succAbove_right_injective (p := b)
      have h2 := congrArg (· j) (hlift_δ x b hb)
      change b.succAbove ((liftFace x b hb) j) = (stdSimplex.asOrderHom x.val) j at h2
      rw [h2]
      have hδ := SimplexCategory.δ_comp_δ (n := m) (i := a') (j := b') (by
        rw [Fin.le_iff_val_le_val]
        have habv : a.val < b.val := hab
        simp only [a', b', Fin.coe_castPred, Fin.val_pred]
        omega)
      have hb' : b'.succ = b := Fin.succ_pred b _
      have ha' : a'.castSucc = a := Fin.castSucc_castPred a _
      rw [hb', ha'] at hδ
      have hstep := congrArg (fun g : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ g.toOrderHom (z j)) hδ
      change b.succAbove (a'.succAbove (z j)) = a.succAbove (b'.succAbove (z j)) at hstep
      have h1' : b'.succAbove (z j) = liftFace x a ha j := congrArg (· j) hz1
      rw [h1'] at hstep
      exact hstep.trans (congrArg (· j) (hlift_δ x a ha))
    have hstep := ConcreteCategory.congr_hom (congr_app (compat a b hpa hpb hab) (op ⦋n⦌)) z
    change (f a).app (op ⦋n⦌) ((stdSimplex.δ b').app (op ⦋n⦌) z) =
      (f b).app (op ⦋n⦌) ((stdSimplex.δ a').app (op ⦋n⦌) z) at hstep
    rw [hz1, hz2] at hstep
    exact hstep
  refine
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun x ↦
        (f (hcover x).choose).app (op ⦋n⦌) (liftFace x (hcover x).choose (hcover x).choose_spec.2)
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ g ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        let i := (hcover x).choose
        have hpi := (hcover x).choose_spec.1
        have hi := (hcover x).choose_spec.2
        let x' := (S : SSet.{u}).map g x
        have hi' : ¬ ∃ j, (stdSimplex.asOrderHom x'.val) j = i := by
          rintro ⟨j, hj⟩
          exact hi ⟨g.unop.toOrderHom j, hj⟩
        change (f (hcover x').choose).app (op ⦋n'⦌)
            (liftFace x' (hcover x').choose (hcover x').choose_spec.2) =
          Y.map g ((f i).app (op ⦋n⦌) (liftFace x i hi))
        rw [hcompat_eval x' (hcover x').choose i (hcover x').choose_spec.1 hpi
          (hcover x').choose_spec.2 hi']
        have hnat := ConcreteCategory.congr_hom ((f i).naturality g) (liftFace x i hi)
        change (f i).app (op ⦋n'⦌) ((Δ[m + 1] : SSet.{u}).map g (liftFace x i hi)) =
          Y.map g ((f i).app (op ⦋n⦌) (liftFace x i hi)) at hnat
        rw [← hnat]
        rfl }

private theorem subcomplexDescFaces_comp {Y : SSet.{u}} {m : ℕ}
    (S : (Δ[m + 2] : SSet.{u}).Subcomplex) (P : Fin (m + 3) → Prop)
    (hcover : ∀ {n : ℕ} (x : (S : SSet.{u}) _⦋n⦌),
      ∃ i : Fin (m + 3), P i ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i)
    (f : Fin (m + 3) → ((Δ[m + 1] : SSet.{u}) ⟶ Y))
    (compat : ∀ (i j : Fin (m + 3)), P i → P j → ∀ (hij : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ f i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ f j)
    (i : Fin (m + 3)) (hpi : P i) (φ : (Δ[m + 1] : SSet.{u}) ⟶ S) (hφ : φ ≫ S.ι = stdSimplex.δ i) :
    φ ≫ subcomplexDescFaces S P hcover f compat = f i := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let y : (S : SSet.{u}) _⦋n⦌ := φ.app (op ⦋n⦌) x
  have hyval : y.val = (stdSimplex.δ i).app (op ⦋n⦌) x := by
    change (φ ≫ S.ι).app (op ⦋n⦌) x = (stdSimplex.δ i).app (op ⦋n⦌) x
    exact ConcreteCategory.congr_hom (congr_app hφ (op ⦋n⦌)) x
  have hyi : ¬ ∃ j, (stdSimplex.asOrderHom y.val) j = i := by
    rintro ⟨j, hj⟩
    rw [hyval] at hj
    exact Fin.succAbove_ne i (x j) hj
  let k := (hcover y).choose
  have hpk := (hcover y).choose_spec.1
  have hnk := (hcover y).choose_spec.2
  change (f k).app (op ⦋n⦌) (stdSimplex.objMk
      { toFun := fun j ↦ finRemove k ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hnk ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono k _ _ ((stdSimplex.asOrderHom y.val).monotone h) }) =
    (f i).app (op ⦋n⦌) x
  have hlift_i : (stdSimplex.objMk
      { toFun := fun j ↦ finRemove i ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hyi ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono i _ _ ((stdSimplex.asOrderHom y.val).monotone h) } :
      (Δ[m + 1] : SSet.{u}) _⦋n⦌) = x := by
    apply stdSimplex.ext; intro j
    apply Fin.succAbove_right_injective (p := i)
    change i.succAbove (finRemove i ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hyi ⟨j, h⟩)) =
      i.succAbove (x j)
    rw [succAbove_finRemove]
    exact congrArg (· j) hyval
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · let i' : Fin (m + 2) := i.pred (Fin.ne_zero_of_lt hlt)
    let k' : Fin (m + 2) := k.castPred (Fin.ne_last_of_lt hlt)
    have hxk' : ¬ ∃ j, (stdSimplex.asOrderHom x) j = k' := by
      rintro ⟨j, hj⟩
      apply hnk
      refine ⟨j, ?_⟩
      have h1 : (stdSimplex.asOrderHom y.val) j = i.succAbove ((stdSimplex.asOrderHom x) j) :=
        congrArg (· j) hyval
      rw [h1, hj, Fin.succAbove_of_castSucc_lt]
      · exact Fin.castSucc_castPred k _
      · rw [Fin.lt_def]; have hltv : k.val < i.val := hlt; simp only [k', Fin.val_castSucc, Fin.coe_castPred]; omega
    let z : (Δ[m] : SSet.{u}) _⦋n⦌ := stdSimplex.objMk
      { toFun := fun j ↦ finRemove k' ((stdSimplex.asOrderHom x) j) (fun h ↦ hxk' ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono k' _ _ ((stdSimplex.asOrderHom x).monotone h) }
    have hz2 : (stdSimplex.δ k').app (op ⦋n⦌) z = x := by
      apply stdSimplex.ext; intro j; exact succAbove_finRemove k' _ (fun h ↦ hxk' ⟨j, h⟩)
    have hz1 : (stdSimplex.δ i').app (op ⦋n⦌) z = stdSimplex.objMk
        { toFun := fun j ↦ finRemove k ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hnk ⟨j, h⟩)
          monotone' := fun _ _ h ↦ finRemove_mono k _ _ ((stdSimplex.asOrderHom y.val).monotone h) } := by
      apply stdSimplex.ext; intro j
      apply Fin.succAbove_right_injective (p := k)
      change k.succAbove (i'.succAbove (z j)) =
        k.succAbove (finRemove k ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hnk ⟨j, h⟩))
      rw [succAbove_finRemove]
      have hδ := SimplexCategory.δ_comp_δ (n := m) (i := k') (j := i') (by
        rw [Fin.le_iff_val_le_val]; have hltv : k.val < i.val := hlt
        simp only [k', i', Fin.coe_castPred, Fin.val_pred]; omega)
      have hi' : i'.succ = i := Fin.succ_pred i _
      have hk' : k'.castSucc = k := Fin.castSucc_castPred k _
      rw [hi', hk'] at hδ
      have hstep := congrArg (fun g : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ g.toOrderHom (z j)) hδ
      change i.succAbove (k'.succAbove (z j)) = k.succAbove (i'.succAbove (z j)) at hstep
      have h2 : k'.succAbove (z j) = x j := congrArg (· j) hz2
      rw [h2] at hstep
      exact hstep.symm.trans (congrArg (· j) hyval).symm
    have hfac := ConcreteCategory.congr_hom (congr_app (compat k i hpk hpi hlt) (op ⦋n⦌)) z
    change (f k).app (op ⦋n⦌) ((stdSimplex.δ i').app (op ⦋n⦌) z) =
      (f i).app (op ⦋n⦌) ((stdSimplex.δ k').app (op ⦋n⦌) z) at hfac
    rw [hz1, hz2] at hfac
    exact hfac
  · rw [hlift_i]
  · let k' : Fin (m + 2) := k.pred (Fin.ne_zero_of_lt hgt)
    let i' : Fin (m + 2) := i.castPred (Fin.ne_last_of_lt hgt)
    have hxk' : ¬ ∃ j, (stdSimplex.asOrderHom x) j = k' := by
      rintro ⟨j, hj⟩
      apply hnk
      refine ⟨j, ?_⟩
      have h1 : (stdSimplex.asOrderHom y.val) j = i.succAbove ((stdSimplex.asOrderHom x) j) :=
        congrArg (· j) hyval
      rw [h1, hj, Fin.succAbove_of_le_castSucc]
      · exact Fin.succ_pred k _
      · rw [Fin.le_iff_val_le_val]; have hgtv : i.val < k.val := hgt
        simp only [k', Fin.val_castSucc, Fin.val_pred]; omega
    let z : (Δ[m] : SSet.{u}) _⦋n⦌ := stdSimplex.objMk
      { toFun := fun j ↦ finRemove k' ((stdSimplex.asOrderHom x) j) (fun h ↦ hxk' ⟨j, h⟩)
        monotone' := fun _ _ h ↦ finRemove_mono k' _ _ ((stdSimplex.asOrderHom x).monotone h) }
    have hz1 : (stdSimplex.δ k').app (op ⦋n⦌) z = x := by
      apply stdSimplex.ext; intro j; exact succAbove_finRemove k' _ (fun h ↦ hxk' ⟨j, h⟩)
    have hz2 : (stdSimplex.δ i').app (op ⦋n⦌) z = stdSimplex.objMk
        { toFun := fun j ↦ finRemove k ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hnk ⟨j, h⟩)
          monotone' := fun _ _ h ↦ finRemove_mono k _ _ ((stdSimplex.asOrderHom y.val).monotone h) } := by
      apply stdSimplex.ext; intro j
      apply Fin.succAbove_right_injective (p := k)
      change k.succAbove (i'.succAbove (z j)) =
        k.succAbove (finRemove k ((stdSimplex.asOrderHom y.val) j) (fun h ↦ hnk ⟨j, h⟩))
      rw [succAbove_finRemove]
      have hδ := SimplexCategory.δ_comp_δ (n := m) (i := i') (j := k') (by
        rw [Fin.le_iff_val_le_val]; have hgtv : i.val < k.val := hgt
        simp only [k', i', Fin.coe_castPred, Fin.val_pred]; omega)
      have hk' : k'.succ = k := Fin.succ_pred k _
      have hi' : i'.castSucc = i := Fin.castSucc_castPred i _
      rw [hk', hi'] at hδ
      have hstep := congrArg (fun g : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ g.toOrderHom (z j)) hδ
      change k.succAbove (i'.succAbove (z j)) = i.succAbove (k'.succAbove (z j)) at hstep
      have h1 : k'.succAbove (z j) = x j := congrArg (· j) hz1
      rw [h1] at hstep
      exact hstep.trans (congrArg (· j) hyval).symm
    have hfac := ConcreteCategory.congr_hom (congr_app (compat i k hpi hpk hgt) (op ⦋n⦌)) z
    change (f i).app (op ⦋n⦌) ((stdSimplex.δ k').app (op ⦋n⦌) z) =
      (f k).app (op ⦋n⦌) ((stdSimplex.δ i').app (op ⦋n⦌) z) at hfac
    rw [hz1, hz2] at hfac
    exact hfac.symm

/-- Key Lemma A: a Kan fibration between `k`-truncated Kan complexes has the right lifting property
against every boundary inclusion `∂Δ[m] ↪ Δ[m]` with `m > k + 1`. -/
theorem hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p]
    {k : ℤ} (hX : IsHomotopyTruncated k X) (hY : IsHomotopyTruncated k Y)
    (m : ℕ) (hm : k + 1 < (m : ℤ)) : HasLiftingProperty (boundary m).ι p := by
  by_cases hk : k ≤ -2
  · have hXw : IsWeaklyContractible X := by simpa only [IsHomotopyTruncated, ite_eq_left hk] using hX
    have hYw : IsWeaklyContractible Y := by simpa only [IsHomotopyTruncated, ite_eq_left hk] using hY
    have hX2 : IsHomotopyTruncated (-2) X := by simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using hXw
    have hY2 : IsHomotopyTruncated (-2) Y := by simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using hYw
    have hXinv := (isHomotopyTruncated_neg_two_iff (X := X)).1 hX2
    have hYinv := (isHomotopyTruncated_neg_two_iff (X := Y)).1 hY2
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hXiso : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hXinv
    have hYiso : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hYinv
    have hcomp : p ≫ stdSimplex.isTerminalObj₀.from Y = stdSimplex.isTerminalObj₀.from X :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hpiso : IsIso (toKanHomotopyCategory.map p) := by
      have : IsIso (toKanHomotopyCategory.map p ≫
          toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y)) := by
        rw [← Functor.map_comp, hcomp]
        exact hXiso
      exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map p)
        (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y))
    obtain ⟨r, ⟨H⟩, ⟨K⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan p).1 hpiso
    have hrlp := rlp_monomorphisms_of_fibration_of_homotopyInverse p r H K
    exact hrlp _ (monomorphisms.infer_property (boundary m).ι)
  · cases m with
    | zero => omega
    | succ r =>
      refine ⟨fun {a b} sq ↦ ?_⟩
      obtain ⟨β, hβ⟩ := hX.exists_simplex_extension (r + 1) hm a
      have hβp : (boundary (r + 1)).ι ≫ (β ≫ p) = (boundary (r + 1)).ι ≫ b := by
        rw [← Category.assoc, hβ, sq.w]
      have hface_eq (i : Fin (r + 2)) :
          stdSimplex.δ i ≫ (β ≫ p) = stdSimplex.δ i ≫ b := by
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
        change stdSimplex.map (SimplexCategory.δ c.succ.succ) ≫
            stdSimplex.map (SimplexCategory.σ (0 : Fin (d + 2))) =
          stdSimplex.map (SimplexCategory.σ (0 : Fin (d + 1))) ≫
            stdSimplex.map (SimplexCategory.δ c.succ)
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1
        apply SimplexCategory.Hom.ext
        ext j
        change ((0 : Fin (d + 2)).predAbove (c.succ.succ.succAbove j)).val =
          (c.succ.succAbove ((0 : Fin (d + 1)).predAbove j)).val
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [Fin.predAbove]
        · have hj1 : (0 : Fin (d + 1)).predAbove j'.succ = j' := by
            simp [Fin.predAbove]
          rw [hj1]
          by_cases h : j'.castSucc < c.succ
          · have h' : j'.succ.castSucc < c.succ.succ := Fin.succ_lt_succ_iff.2 h
            rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
            simp [Fin.predAbove]
          · have hle : c.succ ≤ j'.castSucc := not_lt.1 h
            have hle' : c.succ.succ ≤ j'.succ.castSucc := Fin.succ_le_succ_iff.2 hle
            rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
            simp [Fin.predAbove]
      have compatY : ∀ (i j : Fin (r + 3)), True → True → ∀ (hij : i < j),
          stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ fY i =
            stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ fY j := by
        intro i j _ _ hij
        refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦
          Fin.cases (fun j hij ↦ ?_) (fun i'' j hij ↦ ?_) i' j hij) i j hij
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' ↦
            Fin.cases (fun _ ↦ ?_) (fun j'' _ ↦ ?_) j') j hij
          · change stdSimplex.δ (0 : Fin (r + 2)) ≫ b = stdSimplex.δ (0 : Fin (r + 2)) ≫ (β ≫ p)
            exact (hface_eq 0).symm
          · change stdSimplex.δ j''.succ ≫ b =
              stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ j''.succ ≫ (β ≫ p)
            rw [← Category.assoc, hδ₀σ₀, Category.id_comp]
            exact (hface_eq j''.succ).symm
        · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun j' ↦
            Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j'' _ ↦ ?_) j') j hij
          change stdSimplex.δ j''.succ ≫ (β ≫ p) =
            stdSimplex.δ (1 : Fin (r + 2)) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ j''.succ ≫ (β ≫ p)
          rw [← Category.assoc (stdSimplex.δ 1), hδ₁σ₀, Category.id_comp]
        · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun j' ↦
            Fin.cases (fun h ↦ by simp at h) (fun j'' hlt ↦ ?_) j') j hij
          cases r with
          | zero =>
            have hi0 : i'' = 0 := Fin.eq_zero i''
            have hj0 : j'' = 0 := Fin.eq_zero j''
            subst hi0; subst hj0; exact (lt_irrefl _ hlt).elim
          | succ r' =>
            have hij'' : i'' < j'' := by simpa using hlt
            let i₀ : Fin (r' + 1) := i''.castPred (Fin.ne_last_of_lt hij'')
            let j₀ : Fin (r' + 1) := j''.pred (Fin.ne_zero_of_lt hij'')
            have hle : i₀ ≤ j₀ := by
              rw [Fin.le_iff_val_le_val]; simp only [i₀, j₀, Fin.coe_castPred, Fin.val_pred]
              exact Nat.le_pred_of_lt hij''
            have hii_eq : i''.succ.succ.castPred (Fin.ne_last_of_lt hlt) = i₀.succ.succ := by
              apply Fin.ext; simp [i₀]
            have hjj_eq : j''.succ = j₀.succ.succ := by
              apply Fin.ext; simp [j₀]
            change stdSimplex.δ j''.succ ≫ stdSimplex.σ 0 ≫ stdSimplex.δ i''.succ ≫ (β ≫ p) =
              stdSimplex.δ (i''.succ.succ.castPred (Fin.ne_last_of_lt hlt)) ≫
                stdSimplex.σ 0 ≫ stdSimplex.δ j''.succ ≫ (β ≫ p)
            rw [hii_eq, hjj_eq]
            rw [← Category.assoc (stdSimplex.δ j₀.succ.succ), hδσ j₀,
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
            rw [hdd]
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
        refine Fin.cases (fun h _ _ ↦ (h rfl).elim) (fun i' _ j hij ↦
          Fin.cases (fun j hij ↦ ?_) (fun i'' j hij ↦ ?_) i' j hij) i hi j hij
        · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun j' ↦
            Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j'' _ ↦ ?_) j') j hij
          change stdSimplex.δ j''.succ ≫ β =
            stdSimplex.δ (1 : Fin (r + 2)) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ j''.succ ≫ β
          rw [← Category.assoc (stdSimplex.δ 1), hδ₁σ₀, Category.id_comp]
        · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun j' ↦
            Fin.cases (fun h ↦ by simp at h) (fun j'' hlt ↦ ?_) j') j hij
          cases r with
          | zero =>
            have hi0 : i'' = 0 := Fin.eq_zero i''
            have hj0 : j'' = 0 := Fin.eq_zero j''
            subst hi0; subst hj0; exact (lt_irrefl _ hlt).elim
          | succ r' =>
            have hij'' : i'' < j'' := by simpa using hlt
            let i₀ : Fin (r' + 1) := i''.castPred (Fin.ne_last_of_lt hij'')
            let j₀ : Fin (r' + 1) := j''.pred (Fin.ne_zero_of_lt hij'')
            have hle : i₀ ≤ j₀ := by
              rw [Fin.le_iff_val_le_val]; simp only [i₀, j₀, Fin.coe_castPred, Fin.val_pred]
              exact Nat.le_pred_of_lt hij''
            have hii_eq : i''.succ.succ.castPred (Fin.ne_last_of_lt hlt) = i₀.succ.succ := by
              apply Fin.ext; simp [i₀]
            have hjj_eq : j''.succ = j₀.succ.succ := by
              apply Fin.ext; simp [j₀]
            change stdSimplex.δ j''.succ ≫ stdSimplex.σ 0 ≫ stdSimplex.δ i''.succ ≫ β =
              stdSimplex.δ (i''.succ.succ.castPred (Fin.ne_last_of_lt hlt)) ≫
                stdSimplex.σ 0 ≫ stdSimplex.δ j''.succ ≫ β
            rw [hii_eq, hjj_eq]
            rw [← Category.assoc (stdSimplex.δ j₀.succ.succ), hδσ j₀,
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
            rw [hdd]
      have hcovHorn : ∀ {n : ℕ} (x : (horn (r + 2) 0 : SSet.{u}) _⦋n⦌),
          ∃ i : Fin (r + 3), i ≠ 0 ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x ↦ by
        obtain ⟨i, hi, hne⟩ := (mem_horn_iff_notMem_range x.val 0).1 x.prop
        exact ⟨i, hi, hne⟩
      let hHorn : (horn (r + 2) 0 : SSet.{u}) ⟶ X :=
        subcomplexDescFaces (horn (r + 2) 0) (fun i ↦ i ≠ 0) hcovHorn fX hcompatX
      have hHorn_face (i : Fin (r + 3)) (hi : i ≠ 0) :
          SSet.yonedaEquiv.symm (horn.face (0 : Fin (r + 3)) i hi) ≫ hHorn = fX i := by
        apply subcomplexDescFaces_comp _ _ hcovHorn fX hcompatX i hi
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      have hHorn_sq : hHorn ≫ p = (horn (r + 2) 0).ι ≫ w := by
        apply horn.hom_ext
        intro i hi
        have hfac : SSet.yonedaEquiv.symm (horn.face (0 : Fin (r + 3)) i hi) ≫
            (horn (r + 2) 0).ι = stdSimplex.δ i := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl
        have hcomp : SSet.yonedaEquiv.symm (horn.face (0 : Fin (r + 3)) i hi) ≫ hHorn ≫ p =
            SSet.yonedaEquiv.symm (horn.face (0 : Fin (r + 3)) i hi) ≫ (horn (r + 2) 0).ι ≫ w := by
          rw [← Category.assoc, hHorn_face i hi, hX_face i hi, ← Category.assoc, hfac]
        have hY := congrArg SSet.yonedaEquiv hcomp
        simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hY
      have hLift : HasLiftingProperty (horn (r + 2) 0).ι p :=
        ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance) _
          (SSet.modelCategoryQuillen.horn_ι_mem_J (r + 2) 0)
      obtain ⟨W⟩ := (hLift.sq_hasLift ⟨hHorn_sq⟩).exists_lift
      refine CommSq.HasLift.mk' ⟨stdSimplex.δ (0 : Fin (r + 3)) ≫ W.l, ?_, ?_⟩
      · apply boundary.hom_ext
        intro i
        rw [boundary.ι_ι_assoc]
        have hWface (k : Fin (r + 3)) (hk : k ≠ 0) : stdSimplex.δ k ≫ W.l = fX k := by
          have hfac : SSet.yonedaEquiv.symm (horn.face (0 : Fin (r + 3)) k hk) ≫
              (horn (r + 2) 0).ι = stdSimplex.δ k := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rfl
          rw [← hfac, Category.assoc, W.fac_left, hHorn_face k hk]
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hδ00 : stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.δ (0 : Fin (r + 3)) =
              stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.δ (1 : Fin (r + 3)) := by
            have := SimplexCategory.δ_comp_δ (n := r) (i := (0 : Fin (r + 2))) (j := 0) le_rfl
            exact (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map this.symm).trans
              (stdSimplex.map_comp _ _))
          rw [← Category.assoc, hδ00, Category.assoc, hWface 1 (by simp)]
          change stdSimplex.δ (0 : Fin (r + 2)) ≫ β = boundary.ι (0 : Fin (r + 2)) ≫ a
          rw [← boundary.ι_ι, Category.assoc, hβ]
        · have hδj0 : stdSimplex.δ j.succ ≫ stdSimplex.δ (0 : Fin (r + 3)) =
              stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.δ j.succ.succ := by
            have := SimplexCategory.δ_comp_δ (n := r) (i := (0 : Fin (r + 2))) (j := j.succ)
              (Fin.zero_le _)
            exact (stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map this.symm).trans
              (stdSimplex.map_comp _ _))
          rw [← Category.assoc, hδj0, Category.assoc, hWface j.succ.succ (Fin.succ_ne_zero _)]
          change stdSimplex.δ (0 : Fin (r + 2)) ≫ stdSimplex.σ (0 : Fin (r + 1)) ≫
              stdSimplex.δ j.succ ≫ β = boundary.ι j.succ ≫ a
          rw [← Category.assoc (stdSimplex.δ 0), hδ₀σ₀, Category.id_comp,
            ← boundary.ι_ι, Category.assoc, hβ]
      · rw [Category.assoc, W.fac_right, ← boundary.ι_ι (0 : Fin (r + 3)), Category.assoc, hw,
          hg_face]
        rfl

private theorem whiskerLeft_δ_zero_eq (A : SSet.{u}) :
    A ◁ stdSimplex.δ.{u} (0 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem whiskerLeft_δ_one_eq (A : SSet.{u}) :
    A ◁ stdSimplex.δ.{u} (1 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀]
  · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- Key Lemma B: if every strict vertex fiber of a Kan fibration `p : X ⟶ Y` is `k`-truncated,
then `p` has the right lifting property against `(boundary n).ι` for all `n > k + 1`. -/
theorem hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {k : ℤ}
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v))
    (n : ℕ) (hn : k + 1 < (n : ℤ)) : HasLiftingProperty (boundary n).ι p := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  refine ⟨fun {a g} sq ↦ ?_⟩
  let A : SSet.{u} := boundary.{u} n
  let i : A ⟶ Δ[n] := (boundary.{u} n).ι
  have : Mono i := inferInstanceAs (Mono (boundary.{u} n).ι)
  have hsq : a ≫ p = i ≫ g := sq.w
  let c : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] := standardSimplexCylinderCollapse.{u} n
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hc₀ : SSet.ι₀ ≫ c = stdSimplex.isTerminalObj₀.from _ ≫ v := by
    rw [(standardSimplexCylinderCollapse_endpoints.{u} n).1, SSet.comp_const]
  have hc₁ : SSet.ι₁ ≫ c = 𝟙 _ := (standardSimplexCylinderCollapse_endpoints.{u} n).2
  let sq₁ : CommSq (fst A (Δ[0] : SSet.{u}) ≫ a) (A ◁ stdSimplex.δ (0 : Fin 2)) p
      (i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g) := ⟨by
    simp only [whiskerLeft_δ_zero_eq, Category.assoc, SSet.ι₁_comp_assoc, reassoc_of% hc₁, hsq]⟩
  obtain ⟨fill₁⟩ := ((anodyneExtensions_δ_zero.whiskerLeft A p hp).sq_hasLift sq₁).exists_lift
  let F : A ⊗ (Δ[1] : SSet.{u}) ⟶ X := fill₁.l
  have hF : F ≫ p = i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g := fill₁.fac_right
  have hF₁ : SSet.ι₁ ≫ F = a := by
    have h : fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ F = fst A (Δ[0] : SSet.{u}) ≫ a := by
      rw [← Category.assoc, ← whiskerLeft_δ_zero_eq]
      exact fill₁.fac_left
    let e : A ⟶ A ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
    have he : e ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h
  have hF₀ : (SSet.ι₀ ≫ F) ≫ p = stdSimplex.isTerminalObj₀.from A ≫ v ≫ g := by
    rw [Category.assoc, hF, SSet.ι₀_comp_assoc, reassoc_of% hc₀, ← Category.assoc i,
      stdSimplex.isTerminalObj₀.hom_ext (i ≫ _) (stdSimplex.isTerminalObj₀.from A)]
  let φ : A ⟶ pullback p (v ≫ g) :=
    pullback.lift (SSet.ι₀ ≫ F) (stdSimplex.isTerminalObj₀.from A) hF₀
  have hFibKan : (pullback p (v ≫ g)).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : Fibration (pullback.snd p (v ≫ g)) := by
      rw [HomotopicalAlgebra.fibration_iff]
      intro C D j hj
      have := hp j hj
      exact (IsPullback.of_hasPullback p (v ≫ g)).hasLiftingProperty j
    exact isFibrant_of_fibration (pullback.snd p (v ≫ g))
  obtain ⟨fill₂, hfill₂⟩ := (hv (v ≫ g)).exists_simplex_extension n hn φ
  let E : (Δ[n] : SSet.{u}) ⟶ X := fill₂ ≫ pullback.fst p (v ≫ g)
  have hE₁ : i ≫ E = SSet.ι₀ ≫ F := by
    change i ≫ fill₂ ≫ pullback.fst p (v ≫ g) = _
    rw [← Category.assoc, hfill₂]
    exact pullback.lift_fst _ _ _
  have hE₂ : E ≫ p = SSet.ι₀ ≫ c ≫ g := by
    change (fill₂ ≫ pullback.fst p (v ≫ g)) ≫ p = _
    rw [Category.assoc, pullback.condition, reassoc_of% hc₀, ← Category.assoc fill₂,
      stdSimplex.isTerminalObj₀.hom_ext (fill₂ ≫ _) (stdSimplex.isTerminalObj₀.from _)]
  let j := stdSimplex.δ.{u} (1 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let lower := fst (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E
  have compat : i ▷ (Δ[0] : SSet.{u}) ≫ lower = A ◁ j ≫ F := by
    change i ▷ (Δ[0] : SSet.{u}) ≫ fst (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E =
      A ◁ stdSimplex.δ (1 : Fin 2) ≫ F
    rw [whiskerLeft_δ_one_eq, ← Category.assoc (i ▷ _),
      CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hE₁, Category.assoc]
  let a' := pp.isPushout.desc lower F compat
  let sq₃ : CommSq a' pp.ι p (c ≫ g) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E) ≫ p =
        (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ c ≫ g
      rw [whiskerLeft_δ_one_eq, Category.assoc, hE₂, Category.assoc]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι, hF]
      rfl⟩
  obtain ⟨fill₃⟩ := ((SSet.anodyneExtensions_pushoutObjObjι pp anodyneExtensions_δ_one p
    hp).sq_hasLift sq₃).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ fill₃.l, ?_, ?_⟩
  · have hRight : pp.inr ≫ pp.ι = i ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
    have hDesc : pp.inr ≫ a' = F := pp.isPushout.inr_desc _ _ _
    change i ≫ SSet.ι₁ ≫ fill₃.l = a
    rw [← SSet.ι₁_comp_assoc, ← hRight, Category.assoc, fill₃.fac_left, hDesc, hF₁]
  · rw [Category.assoc, fill₃.fac_right, reassoc_of% hc₁]

/-- If the base and every strict vertex fiber of a Kan fibration `p : X ⟶ Y` are `k`-truncated,
then the total Kan complex `X` is `k`-truncated. -/
theorem isHomotopyTruncated_of_fibration_of_truncated_vertexFibers
    {X Y : SSet.{u}} [Y.KanComplex] (p : X ⟶ Y) [Fibration p] {k : ℤ}
    (hY : IsHomotopyTruncated k Y)
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) :
    IsHomotopyTruncated k X := by
  have : X.KanComplex := isFibrant_of_fibration p
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  obtain ⟨b, hb⟩ := hY.exists_simplex_extension m hm (a ≫ p)
  have hlift := hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers p hv m hm
  obtain ⟨l⟩ := (hlift.sq_hasLift ⟨hb.symm⟩).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- A pullback of `k`-truncated Kan complexes along a Kan fibration is `k`-truncated. -/
theorem isHomotopyTruncated_pullback_of_fibration
    {P X Y Z : SSet.{u}} {f : P ⟶ X} {g : P ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (pb : IsPullback f g p q) [X.KanComplex] [Y.KanComplex] [Z.KanComplex] [Fibration p]
    {k : ℤ} (hX : IsHomotopyTruncated k X) (hY : IsHomotopyTruncated k Y)
    (hZ : IsHomotopyTruncated k Z) : IsHomotopyTruncated k P := by
  have : Fibration g := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A B i hi
    have := (HomotopicalAlgebra.fibration_iff p).1 inferInstance i hi
    exact pb.hasLiftingProperty i
  have : P.KanComplex := isFibrant_of_fibration g
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  obtain ⟨b, hb⟩ := hY.exists_simplex_extension m hm (a ≫ g)
  have hlp : HasLiftingProperty (boundary m).ι p :=
    hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated p hX hZ m hm
  have hlg : HasLiftingProperty (boundary m).ι g := pb.hasLiftingProperty (boundary m).ι
  obtain ⟨l⟩ := (hlg.sq_hasLift ⟨hb.symm⟩).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- Any product of `k`-truncated Kan complexes is a `k`-truncated Kan complex. -/
theorem isHomotopyTruncated_pi {I : Type u} (X : I → SSet.{u}) [∀ i, (X i).KanComplex]
    {k : ℤ} (hX : ∀ i, IsHomotopyTruncated k (X i)) :
    IsHomotopyTruncated k (∏ᶜ X) := by
  have hKan : (∏ᶜ X).KanComplex := by
    apply (kanComplex_iff_hornFilling _).2
    intro n i a
    choose b hb using fun j ↦ (kanComplex_iff_hornFilling (X j)).1 inferInstance n i (a ≫ Pi.π X j)
    exact ⟨Pi.lift b, Pi.hom_ext _ _ fun j ↦ by simp [hb j]⟩
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  choose b hb using fun j ↦ (hX j).exists_simplex_extension m hm (a ≫ Pi.π X j)
  exact ⟨Pi.lift b, Pi.hom_ext _ _ fun j ↦ by simp [hb j]⟩

private def opBoundaryIso (n : ℕ) :
    Arrow.mk (SSet.opFunctor.{u}.map (SSet.boundary n).ι) ≅
      Arrow.mk (SSet.boundary.{u} n).ι := by
  let e := SSet.stdSimplex.opIso.{u} ⦋n⦌
  let A := (SSet.boundary.{u} n).op
  let B := A.preimage e.inv
  have hB : B = SSet.boundary n := by
    ext ⟨⟨d⟩⟩ x
    let y : (Δ[n] : SSet.{u}) _⦋d⦌ := SSet.opObjEquiv (e.inv.app (op ⦋d⦌) x)
    have hmem : x ∈ B.obj (op ⦋d⦌) ↔ y ∈ (SSet.boundary n).obj (op ⦋d⦌) := Iff.rfl
    rw [hmem, mem_boundary_iff_notMem_range, mem_boundary_iff_notMem_range]
    have hy (j : Fin (d + 1)) : y j = (x j.rev).rev := rfl
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i.rev, ?_⟩
      rintro ⟨j, hj⟩
      apply hi
      refine ⟨j.rev, ?_⟩
      rw [hy j.rev, Fin.rev_rev, hj, Fin.rev_rev]
    · rintro ⟨i, hi⟩
      refine ⟨i.rev, ?_⟩
      rintro ⟨j, hj⟩
      apply hi
      refine ⟨j.rev, ?_⟩
      rw [hy j] at hj
      simpa only [Fin.rev_rev] using congrArg Fin.rev hj
  let j : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ e.hom) (by
      rw [← Subcomplex.image_eq_range, ← Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hj : j ≫ B.ι = A.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hk : A.fromPreimage e.inv ≫ A.ι = B.ι ≫ e.inv := Subcomplex.fromPreimage_ι _ _
  let e' : (A : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := j
      inv := A.fromPreimage e.inv
      hom_inv_id := (cancel_mono A.ι).1 (by
        rw [Category.assoc, hk, ← Category.assoc, hj, Category.assoc]; simp)
      inv_hom_id := (cancel_mono B.ι).1 (by
        rw [Category.assoc, hj, ← Category.assoc, hk, Category.assoc]; simp) }
  exact Arrow.isoMk' A.ι (SSet.boundary n).ι (e' ≪≫ Subcomplex.eqToIso hB) e (by
    rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, hj])

/-- The opposite of a Kan complex is a Kan complex. -/
theorem kanComplex_op {K : SSet.{u}} [K.KanComplex] : K.op.KanComplex := by
  have hterm : Arrow.mk (opFunctor.map (terminal.from K)) ≅ Arrow.mk (terminal.from K.op) :=
    Arrow.isoMk (Iso.refl _)
      ((terminalIsTerminal.isTerminalObj opEquivalence.{u}.functor).uniqueUpToIso
        terminalIsTerminal) (terminal.hom_ext _ _)
  apply (kanComplex_iff_hornFilling _).2
  intro n i a
  have hbase : HasLiftingProperty (horn (n + 1) i.rev).ι (terminal.from K) :=
    ((SSet.modelCategoryQuillen.fibration_iff (terminal.from K)).1 inferInstance) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i.rev)
  have hop : HasLiftingProperty (opFunctor.map (horn (n + 1) i.rev).ι)
      (opFunctor.map (terminal.from K)) :=
    (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 hbase
  have hleft : HasLiftingProperty (horn (n + 1) i).ι (opFunctor.map (terminal.from K)) := by
    have h1 := (HasLiftingProperty.iff_of_arrow_iso_left (opHornIso (n + 1) i.rev) _).1 hop
    rw [Fin.rev_rev] at h1
    exact h1
  have hl : HasLiftingProperty (horn (n + 1) i).ι (terminal.from K.op) :=
    (HasLiftingProperty.iff_of_arrow_iso_right _ hterm).1 hleft
  obtain ⟨l⟩ := (hl.sq_hasLift (⟨terminal.hom_ext _ _⟩ :
    CommSq a (horn (n + 1) i).ι (terminal.from K.op) (terminal.from Δ[n + 1]))).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- The opposite of a Kan complex is `k`-truncated if and only if the Kan complex is. -/
theorem isHomotopyTruncated_op_iff {K : SSet.{u}} [K.KanComplex] (k : ℤ) :
    IsHomotopyTruncated k K.op ↔ IsHomotopyTruncated k K := by
  have : K.op.KanComplex := kanComplex_op
  have hterm : Arrow.mk (opFunctor.map (terminal.from K)) ≅ Arrow.mk (terminal.from K.op) :=
    Arrow.isoMk (Iso.refl _)
      ((terminalIsTerminal.isTerminalObj opEquivalence.{u}.functor).uniqueUpToIso
        terminalIsTerminal) (terminal.hom_ext _ _)
  have hlift (m : ℕ) :
      HasLiftingProperty (boundary m).ι (terminal.from K.op) ↔
        HasLiftingProperty (boundary m).ι (terminal.from K) :=
    (HasLiftingProperty.iff_of_arrow_iso_right _ hterm).symm.trans
      ((HasLiftingProperty.iff_of_arrow_iso_left (opBoundaryIso m) _).symm.trans
        (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _ _))
  rw [isHomotopyTruncated_iff_exists_simplex_extension,
    isHomotopyTruncated_iff_exists_simplex_extension]
  have hiff (X : SSet.{u}) (m : ℕ) :
      (∀ a : (∂Δ[m] : SSet.{u}) ⟶ X, ∃ b : (Δ[m] : SSet.{u}) ⟶ X, (boundary m).ι ≫ b = a) ↔
        HasLiftingProperty (boundary m).ι (terminal.from X) := by
    constructor
    · intro h
      refine ⟨fun {a _} _ ↦ ?_⟩
      obtain ⟨b, hb⟩ := h a
      exact CommSq.HasLift.mk' ⟨b, hb, terminal.hom_ext _ _⟩
    · intro h a
      obtain ⟨l⟩ := (h.sq_hasLift (⟨terminal.hom_ext _ _⟩ :
        CommSq a (boundary m).ι (terminal.from X) (terminal.from Δ[m]))).exists_lift
      exact ⟨l.l, l.fac_left⟩
  simp_rw [hiff, hlift]

/-- A limit of a sequential tower `ℕᵒᵖ ⥤ SSet` of `k`-truncated Kan complexes with Kan fibration
bonding maps is `k`-truncated (assuming the limit object is Kan). -/
theorem isHomotopyTruncated_of_isLimit_nat_tower
    {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)
    [c.pt.KanComplex] [∀ n, (F.obj (op n)).KanComplex]
    (hfib : ∀ n : ℕ, Fibration (F.map (homOfLE (Nat.le_succ n)).op))
    {k : ℤ} (hF : ∀ n : ℕ, IsHomotopyTruncated k (F.obj (op n))) :
    IsHomotopyTruncated k c.pt := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  let liftStep (n : ℕ) (prev : { b : (Δ[m] : SSet.{u}) ⟶ F.obj (Opposite.op n) //
      (boundary m).ι ≫ b = a ≫ c.π.app (Opposite.op n) }) :
      { b : (Δ[m] : SSet.{u}) ⟶ F.obj (Opposite.op (n + 1)) //
        (boundary m).ι ≫ b = a ≫ c.π.app (Opposite.op (n + 1)) ∧
        b ≫ F.map (homOfLE (Nat.le_succ n)).op = prev.val } := by
    let p := F.map (homOfLE (Nat.le_succ n)).op
    let _ : Fibration p := hfib n
    have hlp : HasLiftingProperty (boundary m).ι p :=
      hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated p
        (hF (n + 1)) (hF n) m hm
    have hsq : (a ≫ c.π.app (Opposite.op (n + 1))) ≫ p = (boundary m).ι ≫ prev.val := by
      rw [prev.property, Category.assoc, c.w]
    let liftObj := Classical.choice (hlp.sq_hasLift ⟨hsq⟩).exists_lift
    exact ⟨liftObj.l, liftObj.fac_left, liftObj.fac_right⟩
  let step : ∀ n : ℕ, { b : (Δ[m] : SSet.{u}) ⟶ F.obj (Opposite.op n) //
      (boundary m).ι ≫ b = a ≫ c.π.app (Opposite.op n) } := fun n ↦
    Nat.rec
      (let h0 := (hF 0).exists_simplex_extension m hm (a ≫ c.π.app (Opposite.op 0))
       ⟨h0.choose, h0.choose_spec⟩)
      (fun n prev ↦ ⟨(liftStep n prev).val, (liftStep n prev).property.1⟩)
      n
  have hstep_succ (n : ℕ) :
      (step (n + 1)).val ≫ F.map (homOfLE (Nat.le_succ n)).op = (step n).val :=
    (liftStep n (step n)).property.2
  have hstep_le : ∀ {i j : ℕ} (h : i ≤ j),
      (step j).val ≫ F.map (homOfLE h).op = (step i).val := by
    intro i j h
    induction j with
    | zero =>
      have hi : i = 0 := Nat.le_zero.1 h
      subst hi
      change (step 0).val ≫ F.map (𝟙 (Opposite.op 0)) = (step 0).val
      rw [F.map_id, Category.comp_id]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · change (step (j + 1)).val ≫ F.map (𝟙 (Opposite.op (j + 1))) = (step (j + 1)).val
        rw [F.map_id, Category.comp_id]
      · have hij : i ≤ j := Nat.lt_succ_iff.1 hlt
        have hcomp : (homOfLE h).op =
            (homOfLE (Nat.le_succ j)).op ≫ (homOfLE hij).op := rfl
        rw [hcomp, F.map_comp, ← Category.assoc, hstep_succ j, ih hij]
  let cone : Cone F :=
    { pt := Δ[m]
      π :=
        { app := fun n ↦ (step n.unop).val
          naturality := fun n n' f ↦ by
            change 𝟙 Δ[m] ≫ (step n'.unop).val = (step n.unop).val ≫ F.map f
            rw [Category.id_comp]
            exact (hstep_le (leOfHom f.unop)).symm } }
  refine ⟨hc.lift cone, hc.hom_ext fun n ↦ ?_⟩
  rw [Category.assoc, hc.fac cone n]
  exact (step n.unop).property

/-! ### Section 2: Definition 5.5.6.1 (Truncated objects) -/

/-- **HTT Definition 5.5.6.1.** An object `c` of an ∞-category `C` is `k`-truncated if for every
object `d ∈ C`, the right mapping space `Hom^R_C(d, c)` is `k`-truncated. At `k = -2` this
characterizes final objects (`isTruncatedObject_neg_two_iff_isFinal`,
`isTruncatedObject_neg_two_iff_isHFinal`). -/
@[expose]
def IsTruncatedObject {C : SSet.{u}} (k : ℤ) (c : C _⦋0⦌) : Prop :=
  ∀ d : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace d c)

/-- **HTT Definition 5.5.6.1.** An object of an ∞-category is discrete if it is `0`-truncated. -/
abbrev IsDiscreteObject {C : SSet.{u}} (c : C _⦋0⦌) : Prop :=
  IsTruncatedObject 0 c

/-- The object property on the homotopy category selecting the `k`-truncated objects. -/
@[expose]
def truncatedObjectProperty (k : ℤ) (C : SSet.{u}) : ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsTruncatedObject k (SSet.HomotopyCategory.objEquiv x)

/-- **HTT Definition 5.5.6.1.** The full subcategory `τ≤k C` of `C` spanned by the
`k`-truncated objects. -/
abbrev truncatedObjects (k : ℤ) (C : SSet.{u}) : C.Subcomplex :=
  fullSubcategory C (truncatedObjectProperty k C)

/-- Truncation of an object in an ∞-category is monotone in the truncation level `k`. -/
theorem IsTruncatedObject.mono {C : SSet.{u}} [C.Quasicategory] {k l : ℤ} {c : C _⦋0⦌}
    (hkl : k ≤ l) (hc : IsTruncatedObject k c) : IsTruncatedObject l c := fun d ↦ by
  have : (rightMappingSpace d c).KanComplex := rightMappingSpace_kanComplex d c
  exact (hc d).mono hkl

/-- **HTT Definition 5.5.6.1** (convention at `k = -2`): an object of an ∞-category is
`(-2)`-truncated if and only if it is strongly final (`IsFinal`). -/
theorem isTruncatedObject_neg_two_iff_isFinal {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    IsTruncatedObject (-2) c ↔ IsFinal C c := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection c]
  constructor
  · intro hc
    apply trivialKanFibrations_of_isRightFibration_of_contractibleFibers
      (simplicialOvercategoryProjection (SSet.const c))
      (isRightFibration_simplicialOvercategoryProjection (SSet.const c))
    intro t
    let d : C _⦋0⦌ := SSet.yonedaEquiv t
    have ht : t = SSet.const d := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [ht]
    have : (rightMappingSpace d c).KanComplex := rightMappingSpace_kanComplex d c
    have hinv := (isHomotopyTruncated_neg_two_iff (X := rightMappingSpace d c)).1 (hc d)
    let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hcomp : terminal.from (rightMappingSpace d c) ≫ e.hom =
        stdSimplex.isTerminalObj₀.from (rightMappingSpace d c) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (⊤_ SSet.{u}).KanComplex := isFibrant_of_fibration e.hom
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.inv
      (by rw [Category.id_comp, ← hcomp, Category.assoc, e.hom_inv_id, Category.comp_id]) hinv
  · intro htriv d
    let pc : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
    let pd : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
    have hpb : IsPullback (pullback.fst (simplicialOvercategoryProjection pc) pd)
        (pullback.snd (simplicialOvercategoryProjection pc) pd)
        (simplicialOvercategoryProjection pc) pd :=
      IsPullback.of_hasPullback _ _
    have hfib : trivialKanFibrations (pullback.snd (simplicialOvercategoryProjection pc) pd) := by
      intro A B i hi
      have := htriv i hi
      exact hpb.hasLiftingProperty i
    have hge : simplicialGeometricWeakEquivalences
        (stdSimplex.isTerminalObj₀.from (rightMappingSpace d c)) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
        (pullback.snd _ _)]
      exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations hfib
    simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).2
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hge)

/-- **HTT Definition 5.5.6.1** (convention at `k = -2`): an object of an ∞-category is
`(-2)`-truncated if and only if it is final in the `H`-enriched sense (`SimplicialMap.IsHFinal`). -/
theorem isTruncatedObject_neg_two_iff_isHFinal {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    IsTruncatedObject (-2) c ↔ SimplicialMap.IsHFinal c :=
  (isTruncatedObject_neg_two_iff_isFinal c).trans
    (SimplicialMap.isHFinal_iff_isFinal c).symm

/-- Truncation of `leftMappingSpace x y` agrees with truncation of `rightMappingSpace x y`. -/
private theorem isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace
    {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (leftMappingSpace x y) ↔
      IsHomotopyTruncated k (rightMappingSpace x y) := by
  have : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have : (LeanFormalizations.Quasicategories.cylinderMappingFiber x y).KanComplex :=
    cylinderMappingFiber_kanComplex x y
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y) k).trans
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x y) k).symm

/-- Truncation of `rightMappingSpace` in `C.op` agrees with truncation of `rightMappingSpace`
in `C` with reversed endpoints. -/
private theorem isHomotopyTruncated_rightMappingSpace_op_iff
    {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k
        (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ↔
      IsHomotopyTruncated k (rightMappingSpace x y) := by
  have : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let e1 := rightMappingSpaceIso (X := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  let e2 := leftMappingSpaceOpIso x y
  have h1 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e1.hom) k
  have h2 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e2.hom) k
  exact h1.trans (h2.symm.trans ((isHomotopyTruncated_op_iff k).trans
    (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace x y k)))

/-- Isomorphic objects in `C.HomotopyCategory` have `k`-truncated right mapping spaces out of
the same source simultaneously. -/
private theorem isHomotopyTruncated_rightMappingSpace_iff_of_iso_right
    {C : SSet.{u}} [C.Quasicategory] (d : C _⦋0⦌) {c₁ c₂ : C _⦋0⦌}
    (α : SSet.HomotopyCategory.mk c₁ ≅ SSet.HomotopyCategory.mk c₂) (k : ℤ) :
    IsHomotopyTruncated k (rightMappingSpace d c₁) ↔
      IsHomotopyTruncated k (rightMappingSpace d c₂) := by
  let q := simplicialUndercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  have hq : IsLeftFibration q := isLeftFibration_simplicialUndercategoryProjection (SSet.const d)
  let T := leftFibrationTransport q hq
  let eKan := T.mapIso α
  obtain ⟨f, hf⟩ := Quot.exists_rep eKan.hom
  have hfIso : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf f) := by
    have heq : LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf f = eKan.hom := hf
    rw [heq]; infer_instance
  have hInv : HasSimplicialHomotopyInverse f :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      f).1 hfIso
  have hfib (x : C _⦋0⦌) :
      IsHomotopyTruncated k (rightMappingSpace d x) ↔
        IsHomotopyTruncated k ((T.obj (.mk x)).obj) := by
    have heq : SSet.yonedaEquiv.symm x = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    have hL : IsHomotopyTruncated k (leftMappingSpace d x) ↔
        IsHomotopyTruncated k (simplicialUndercategoryFiber (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
          (SSet.const x)) := by
      let eIso : simplicialUndercategoryFiber (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
          (SSet.const x) ≅ leftMappingSpace d x :=
        simplicialUndercategoryFiberIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
          (SSet.const x)
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso eIso.hom) k).symm
    have hT : (T.obj (.mk x)).obj = pullback q (SSet.yonedaEquiv.symm x) :=
      leftFibrationTransport_obj_mk_obj q hq x
    rw [hT, heq]
    exact (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace d x k).symm.trans hL
  rw [hfib c₁, hfib c₂]
  exact isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hInv k

private def localNerveOpHom {𝒜 : Type u} [SmallCategory 𝒜] (n : ℕ)
    (F : ComposableArrows 𝒜 n) : ComposableArrows 𝒜ᵒᵖ n where
  obj i := op (F.obj i.rev)
  map {i j} hij := (F.map (homOfLE (Fin.rev_le_rev.2 (leOfHom hij)))).op
  map_id i := by
    have h1 : homOfLE (Fin.rev_le_rev.2 (leOfHom (𝟙 i))) = 𝟙 i.rev := Subsingleton.elim _ _
    rw [h1, F.map_id]; rfl
  map_comp {i j k} hij hjk := by
    have h1 : homOfLE (Fin.rev_le_rev.2 (leOfHom (hij ≫ hjk))) =
        homOfLE (Fin.rev_le_rev.2 (leOfHom hjk)) ≫
        homOfLE (Fin.rev_le_rev.2 (leOfHom hij)) := Subsingleton.elim _ _
    rw [h1, F.map_comp]; rfl

private def localNerveOpInv {𝒜 : Type u} [SmallCategory 𝒜] (n : ℕ)
    (G : ComposableArrows 𝒜ᵒᵖ n) : ComposableArrows 𝒜 n where
  obj i := (G.obj i.rev).unop
  map {i j} hij := (G.map (homOfLE (Fin.rev_le_rev.2 (leOfHom hij)))).unop
  map_id i := by
    have h1 : homOfLE (Fin.rev_le_rev.2 (leOfHom (𝟙 i))) = 𝟙 i.rev := Subsingleton.elim _ _
    rw [h1, G.map_id]; rfl
  map_comp {i j k} hij hjk := by
    have h1 : homOfLE (Fin.rev_le_rev.2 (leOfHom (hij ≫ hjk))) =
        homOfLE (Fin.rev_le_rev.2 (leOfHom hjk)) ≫
        homOfLE (Fin.rev_le_rev.2 (leOfHom hij)) := Subsingleton.elim _ _
    rw [h1, G.map_comp]; rfl

/-- Local isomorphism `(nerve 𝒜).op ≅ nerve 𝒜ᵒᵖ` with transparent action on vertices. -/
private def localNerveOpIso (𝒜 : Type u) [SmallCategory 𝒜] :
    (nerve 𝒜).op ≅ nerve 𝒜ᵒᵖ :=
  NatIso.ofComponents
    (fun ⟨⟨n⟩⟩ ↦
      { hom := ↾localNerveOpHom n
        inv := ↾localNerveOpInv n
        hom_inv_id := by
          apply ConcreteCategory.hom_ext; intro F
          let F' : ComposableArrows 𝒜 n := F
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
          · change F'.obj i.rev.rev = F'.obj i
            rw [Fin.rev_rev]
          · have h1 : homOfLE (Fin.rev_le_rev.2 (leOfHom (homOfLE (Fin.rev_le_rev.2 (leOfHom hij))))) =
                eqToHom (Fin.rev_rev i) ≫ hij ≫ eqToHom (Fin.rev_rev j).symm := Subsingleton.elim _ _
            change F'.map _ = eqToHom _ ≫ F'.map hij ≫ eqToHom _
            rw [h1, F'.map_comp, F'.map_comp, eqToHom_map, eqToHom_map]
        inv_hom_id := by
          apply ConcreteCategory.hom_ext; intro G
          let G' : ComposableArrows 𝒜ᵒᵖ n := G
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
          · change G'.obj i.rev.rev = G'.obj i
            rw [Fin.rev_rev]
          · have h1 : homOfLE (Fin.rev_le_rev.2 (leOfHom (homOfLE (Fin.rev_le_rev.2 (leOfHom hij))))) =
                eqToHom (Fin.rev_rev i) ≫ hij ≫ eqToHom (Fin.rev_rev j).symm := Subsingleton.elim _ _
            change G'.map _ = eqToHom _ ≫ G'.map hij ≫ eqToHom _
            rw [h1, G'.map_comp, G'.map_comp, eqToHom_map, eqToHom_map] })
    (fun {d e} f ↦ by
      rcases d with ⟨⟨m⟩⟩; rcases e with ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext; intro F
      let F' : ComposableArrows 𝒜 m := F
      have hObj (i : Fin (n + 1)) :
          (SimplexCategory.rev.map f.unop).toOrderHom i.rev = (f.unop.toOrderHom i).rev := by
        change (f.unop.toOrderHom i.rev.rev).rev = (f.unop.toOrderHom i).rev
        rw [Fin.rev_rev]
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
      · change op (F'.obj ((SimplexCategory.rev.map f.unop).toOrderHom i.rev)) =
          op (F'.obj (f.unop.toOrderHom i).rev)
        rw [hObj i]
      · have h1 : homOfLE ((SimplexCategory.rev.map f.unop).toOrderHom.monotone
            (leOfHom (homOfLE (Fin.rev_le_rev.2 (leOfHom hij))))) =
            eqToHom (hObj j) ≫ homOfLE (Fin.rev_le_rev.2 (f.unop.toOrderHom.monotone (leOfHom hij))) ≫
            eqToHom (hObj i).symm := Subsingleton.elim _ _
        change (F'.map (homOfLE ((SimplexCategory.rev.map f.unop).toOrderHom.monotone
            (leOfHom (homOfLE (Fin.rev_le_rev.2 (leOfHom hij))))))).op =
          eqToHom _ ≫ (F'.map _).op ≫ eqToHom _
        rw [h1, F'.map_comp, F'.map_comp]
        simp only [op_comp, eqToHom_map, eqToHom_op, Category.assoc]
        rfl)

/-- Contravariant functor `C.HomotopyCategory ⥤ C.op.HomotopyCategoryᵒᵖ` induced by the
simplicial opposite. -/
private def homotopyCategoryToOp (C : SSet.{u}) :
    C.HomotopyCategory ⥤ C.op.HomotopyCategoryᵒᵖ := by
  let u : C.op ⟶ nerve C.op.HomotopyCategory := nerveAdjunction.unit.app C.op
  let m : C ⟶ nerve (C.op.HomotopyCategoryᵒᵖ) :=
    (SSet.opFunctorCompOpFunctorIso.app C).inv ≫ SSet.opFunctor.map u ≫
      (localNerveOpIso C.op.HomotopyCategory).hom
  exact ((nerveAdjunction.homEquiv C (Cat.of C.op.HomotopyCategoryᵒᵖ)).symm m).toFunctor

private theorem homotopyCategoryToOp_obj_mk (C : SSet.{u}) (x : C _⦋0⦌) :
    (homotopyCategoryToOp C).obj (SSet.HomotopyCategory.mk x) =
      op (SSet.HomotopyCategory.mk (X := C.op) (SSet.opObjEquiv.symm x)) := by
  let u : C.op ⟶ nerve C.op.HomotopyCategory := nerveAdjunction.unit.app C.op
  let m : C ⟶ nerve (C.op.HomotopyCategoryᵒᵖ) :=
    (SSet.opFunctorCompOpFunctorIso.app C).inv ≫ SSet.opFunctor.map u ≫
      (localNerveOpIso C.op.HomotopyCategory).hom
  have hm : nerveAdjunction.unit.app C ≫ nerveMap (homotopyCategoryToOp C) = m :=
    (nerveAdjunction.homEquiv C (Cat.of C.op.HomotopyCategoryᵒᵖ)).apply_symm_apply m
  have h0 := congrArg nerveEquiv (ConcreteCategory.congr_hom (congr_app hm (op ⦋0⦌)) x)
  have hlhs : nerveEquiv ((nerveAdjunction.unit.app C ≫ nerveMap (homotopyCategoryToOp C)).app
      (op ⦋0⦌) x) = (homotopyCategoryToOp C).obj (SSet.HomotopyCategory.mk x) := by
    change (homotopyCategoryToOp C).obj (nerveEquiv ((nerveAdjunction.unit.app C).app (op ⦋0⦌) x)) = _
    rw [nerveAdjunction_unit_vertex]
  have hrhs : nerveEquiv (m.app (op ⦋0⦌) x) =
      op (SSet.HomotopyCategory.mk (X := C.op) (SSet.opObjEquiv.symm x)) := by
    change op (nerveEquiv ((nerveAdjunction.unit.app C.op).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) = _
    rw [nerveAdjunction_unit_vertex]
  exact hlhs.symm.trans (h0.trans hrhs)

/-- Isomorphic objects in `C.HomotopyCategory` have `k`-truncated right mapping spaces into the
same target simultaneously. -/
private theorem isHomotopyTruncated_rightMappingSpace_iff_of_iso_left
    {C : SSet.{u}} [C.Quasicategory] {d₁ d₂ : C _⦋0⦌}
    (α : SSet.HomotopyCategory.mk d₁ ≅ SSet.HomotopyCategory.mk d₂) (c : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (rightMappingSpace d₁ c) ↔
      IsHomotopyTruncated k (rightMappingSpace d₂ c) := by
  have : C.op.Quasicategory := quasicategory_op
  rw [← isHomotopyTruncated_rightMappingSpace_op_iff d₁ c k,
    ← isHomotopyTruncated_rightMappingSpace_op_iff d₂ c k]
  let e := (homotopyCategoryToOp C).mapIso α
  let β : SSet.HomotopyCategory.mk (X := C.op) (SSet.opObjEquiv.symm d₂) ≅
      SSet.HomotopyCategory.mk (X := C.op) (SSet.opObjEquiv.symm d₁) :=
    (Iso.unop (eqToIso (homotopyCategoryToOp_obj_mk C d₁).symm ≪≫ e ≪≫
      eqToIso (homotopyCategoryToOp_obj_mk C d₂)))
  exact isHomotopyTruncated_rightMappingSpace_iff_of_iso_right (C := C.op)
    (SSet.opObjEquiv.symm c) β.symm k

/-- Being `k`-truncated is invariant under isomorphism in the homotopy category. -/
theorem isTruncatedObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory] {c₁ c₂ : C _⦋0⦌}
    (α : SSet.HomotopyCategory.mk c₁ ≅ SSet.HomotopyCategory.mk c₂) (k : ℤ) :
    IsTruncatedObject k c₁ ↔ IsTruncatedObject k c₂ :=
  forall_congr' fun d ↦ isHomotopyTruncated_rightMappingSpace_iff_of_iso_right d α k

/-- Categorical equivalences between ∞-categories preserve and reflect `k`-truncated objects. -/
theorem isTruncatedObject_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f)
    {k : ℤ} (c : C _⦋0⦌) :
    IsTruncatedObject k (f.app (op ⦋0⦌) c) ↔ IsTruncatedObject k c := by
  have hfc : SimplicialMap.IsCategoricalEquivalence f := .of_categoricalEquivalences f hf
  have hfm := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    f).1 hf).2
  have hES : (SSet.mapHomotopyCategory f).EssSurj :=
    (hfc.isEquivalence_mapHomotopyCategory).essSurj
  have hmap (d : C _⦋0⦌) :
      IsHomotopyTruncated k (rightMappingSpace d c) ↔
        IsHomotopyTruncated k (rightMappingSpace (f.app (op ⦋0⦌) d) (f.app (op ⦋0⦌) c)) := by
    have hm := hfm d c
    have h1 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso d c).hom) k
    have h2 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hm) k
    have h3 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (rightMappingSpaceIso (f.app (op ⦋0⦌) d) (f.app (op ⦋0⦌) c)).hom) k
    exact h1.trans (h2.trans h3.symm)
  constructor
  · intro hc d
    exact (hmap d).2 (hc (f.app (op ⦋0⦌) d))
  · intro hc d'
    obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (SSet.mapHomotopyCategory f)
      (SSet.HomotopyCategory.mk d')
    induction a using SSet.HomotopyCategory.rec with
    | mk d =>
      exact (isHomotopyTruncated_rightMappingSpace_iff_of_iso_left e (f.app (op ⦋0⦌) c) k).1
        ((hmap d).1 (hc d))

/-- Every object of `τ≤k C` is `k`-truncated in `τ≤k C`. -/
theorem isTruncatedObject_in_truncatedObjects {C : SSet.{u}} [C.Quasicategory]
    (k : ℤ) (c : (truncatedObjects k C : SSet.{u}) _⦋0⦌) :
    IsTruncatedObject k c := by
  intro d
  let i := (truncatedObjects k C).ι
  have hIso := isIso_rightMappingSpaceMap_fullSubcategory_ι (truncatedObjectProperty k C) d c
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso d c).hom) k).2
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap i d c)) k).2
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (rightMappingSpaceIso (i.app (op ⦋0⦌) d) (i.app (op ⦋0⦌) c)).hom) k).1
  exact ((mem_fullSubcategory_obj_zero (truncatedObjectProperty k C) c.val).1 c.prop)
    (i.app (op ⦋0⦌) d)

/-! ### Section 3: Notation 5.5.6.2 (`Disc(C)`) -/

/-- **HTT Notation 5.5.6.2.** The ordinary category `Disc(C)` of discrete objects of an
∞-category `C`, defined as the homotopy category of the full subcategory `τ≤0 C`. -/
abbrev discreteObjectsCategory (C : SSet.{u}) : Type u :=
  (truncatedObjects 0 C : SSet.{u}).HomotopyCategory

/-- Helper: `SSet.yonedaEquiv (stdSimplex.map d ≫ a) = X.map d.op (SSet.yonedaEquiv a)`. -/
private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : SimplexCategory}
    (d : m ⟶ n) (a : (Δ[n.len] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.map d ≫ a) = X.map d.op (SSet.yonedaEquiv a) := by
  have h1 := ConcreteCategory.congr_hom (a.naturality d.op) (stdSimplex.objEquiv.symm (𝟙 n))
  have h2 : (Δ[n.len] : SSet.{u}).map d.op (stdSimplex.objEquiv.symm (𝟙 n)) =
      (stdSimplex.map d).app (op m) (stdSimplex.objEquiv.symm (𝟙 m)) := by
    apply stdSimplex.ext; intro i; rfl
  change a.app (op m) ((stdSimplex.map d).app (op m) (stdSimplex.objEquiv.symm (𝟙 m))) =
    X.map d.op (a.app (op n) (stdSimplex.objEquiv.symm (𝟙 n)))
  rw [← h2]
  exact h1

private def nerveRightMappingArrow {𝒜 : Type u} [SmallCategory 𝒜]
    (x y : (nerve 𝒜) _⦋0⦌) (n : ℕ) (φ : nerveEquiv x ⟶ nerveEquiv y) :
    ComposableArrows 𝒜 (n + 1) where
  obj i := if i = Fin.last (n + 1) then nerveEquiv y else nerveEquiv x
  map {i j} hij :=
    if hj : j = Fin.last (n + 1) then
      if hi : i = Fin.last (n + 1) then
        eqToHom (by simp only [hi, hj, ite_true])
      else
        eqToHom (by simp only [hi, ite_false]) ≫ φ ≫ eqToHom (by simp only [hj, ite_true])
    else
      have hi : i ≠ Fin.last (n + 1) := fun h ↦
        hj (le_antisymm (Fin.le_last _) (h ▸ leOfHom hij))
      eqToHom (by simp only [hi, hj, ite_false])
  map_id i := by by_cases hi : i = Fin.last (n + 1) <;> simp [hi]
  map_comp {i j k} hij hjk := by
    by_cases hk : k = Fin.last (n + 1)
    · by_cases hj : j = Fin.last (n + 1)
      · by_cases hi : i = Fin.last (n + 1) <;> simp [hi, hj, hk]
      · have hi : i ≠ Fin.last (n + 1) := fun h ↦
          hj (le_antisymm (Fin.le_last _) (h ▸ leOfHom hij))
        simp [hi, hj, hk]
    · have hj : j ≠ Fin.last (n + 1) := fun h ↦
        hk (le_antisymm (Fin.le_last _) (h ▸ leOfHom hjk))
      simp [hj, hk]

private theorem augmentedInl'_eval (n : ℕ) (i : Fin (n + 1)) :
    (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i = i.castSucc := by
  rw [AugmentedSimplexCategory.inl'_eval]
  rfl

private theorem augmentedInr'_eval (n : ℕ) :
    (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 = Fin.last (n + 1) := by
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext; simp

private def nerveRightMappingToHom {𝒜 : Type u} [SmallCategory 𝒜]
    (x y : (nerve 𝒜) _⦋0⦌) (n : ℕ)
    (a : { a : (Δ[n + 1] : SSet.{u}) ⟶ nerve 𝒜 //
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const x ∧
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const y }) :
    nerveEquiv x ⟶ nerveEquiv y := by
  let F : ComposableArrows 𝒜 (n + 1) := SSet.yonedaEquiv a.val
  have hF_inl : (nerve 𝒜).map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).op F =
      SSet.yonedaEquiv (SSet.const x : (Δ[n] : SSet.{u}) ⟶ nerve 𝒜) :=
    (yonedaEquiv_stdSimplex_map_comp _ a.val).symm.trans (congrArg SSet.yonedaEquiv a.property.1)
  have hF_inr : (nerve 𝒜).map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).op F =
      SSet.yonedaEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ nerve 𝒜) :=
    (yonedaEquiv_stdSimplex_map_comp _ a.val).symm.trans (congrArg SSet.yonedaEquiv a.property.2)
  have hx : F.obj (Fin.last n).castSucc = nerveEquiv x := by
    have h := congrArg (fun G : ComposableArrows 𝒜 n ↦ G.obj (Fin.last n)) hF_inl
    change F.obj ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom (Fin.last n)) = nerveEquiv x at h
    rwa [augmentedInl'_eval] at h
  have hy : F.obj (Fin.last (n + 1)) = nerveEquiv y := by
    have h := congrArg (fun G : ComposableArrows 𝒜 0 ↦ G.obj 0) hF_inr
    change F.obj ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom 0) = nerveEquiv y at h
    rwa [augmentedInr'_eval] at h
  exact eqToHom hx.symm ≫ F.map (homOfLE (Fin.le_last _)) ≫ eqToHom hy

private theorem nerve_map_apply_obj {𝒜 : Type u} [SmallCategory 𝒜]
    {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) (F : (nerve 𝒜) _⦋n⦌) (i : Fin (m + 1)) :
    ((nerve 𝒜).map d.op F).obj i = F.obj (d.toOrderHom i) := rfl

private theorem nerve_map_apply_map {𝒜 : Type u} [SmallCategory 𝒜]
    {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) (F : (nerve 𝒜) _⦋n⦌) {i j : Fin (m + 1)} (hij : i ⟶ j) :
    ((nerve 𝒜).map d.op F).map hij =
      F.map (homOfLE (d.toOrderHom.monotone (leOfHom hij))) := rfl

private theorem eqToHom_conj_id {𝒞 : Type u} [Category 𝒞] {A B : 𝒞}
    (h1 : A = B) (h2 : B = A) : 𝟙 A = eqToHom h1 ≫ eqToHom h2 := by
  subst h1; simp

private theorem map_eq_eqToHom_of_conj_id {𝒞 : Type u} [Category 𝒞] {A B C D X : 𝒞}
    {f : B ⟶ C} {h1 : A = B} {h2 : C = D} {k1 : A = X} {k2 : X = D}
    (h : eqToHom h1 ≫ f ≫ eqToHom h2 = eqToHom k1 ≫ 𝟙 X ≫ eqToHom k2) :
    f = eqToHom (h1.symm.trans (k1.trans (k2.trans h2.symm))) := by
  subst h1; subst h2; subst k1; subst k2; simpa using h

private theorem eqToHom_conj_left_eq {𝒞 : Type u} [Category 𝒞] {A₁ A₂ A₂' A₃ B₁ B₂ B₃ : 𝒞}
    (f : A₃ ⟶ B₁)
    (p1 : A₁ = A₂) (p2 : A₂ = A₃) (q1 : B₁ = B₂) (q2 : B₂ = B₃)
    (r1 : A₁ = A₂') (r2 : A₂' = A₃) (s : B₁ = B₃) :
    eqToHom p1 ≫ (eqToHom p2 ≫ f ≫ eqToHom q1) ≫ eqToHom q2 =
      eqToHom r1 ≫ (eqToHom r2 ≫ f) ≫ eqToHom s := by
  subst p1; subst p2; subst q1; subst q2; subst r1; simp

private theorem eqToHom_conj_triple_id {𝒞 : Type u} [Category 𝒞] {A B C C' D' D E F : 𝒞}
    (f' : C' ⟶ D')
    (p1 : A = B) (p2 : B = C) (p3 : C = C') (q1 : D' = D) (q2 : D = E) (q3 : E = F)
    (hA : A = C') (hF : D' = F) :
    eqToHom p1 ≫ (eqToHom p2 ≫ (eqToHom p3 ≫ f' ≫ eqToHom q1) ≫ eqToHom q2) ≫ eqToHom q3 =
      eqToHom hA ≫ f' ≫ eqToHom hF := by
  subst p1; subst p2; subst p3; subst q1; subst q2; subst q3; simp

private theorem eqToHom_triple {𝒞 : Type u} [Category 𝒞] {A B C D : 𝒞}
    (p : A = B) (q : B = C) (r : C = D) (s : A = D) :
    eqToHom s = eqToHom p ≫ eqToHom q ≫ eqToHom r := by
  subst p; subst q; subst r; simp

private theorem functor_map_eqToHom_conj2 {𝒜 ℬ : Type u} [Category 𝒜] [Category ℬ]
    (F : 𝒜 ⥤ ℬ) {A₁ A₂ B₁ B₂ : 𝒜} {X Y : ℬ}
    (h1 : F.obj A₁ = X) (h2 : X = F.obj A₂) (h3 : F.obj B₁ = Y) (h4 : Y = F.obj B₂)
    (f : A₂ ⟶ B₁) (k1 : A₁ = A₂) (k2 : B₁ = B₂) :
    eqToHom h1 ≫ (eqToHom h2 ≫ F.map f ≫ eqToHom h3) ≫ eqToHom h4 =
      F.map (eqToHom k1 ≫ f ≫ eqToHom k2) := by
  subst k1; subst k2; subst h1; subst h3; simp

private theorem yonedaEquiv_const_nerve {𝒜 : Type u} [SmallCategory 𝒜]
    (x : (nerve 𝒜) _⦋0⦌) (n : ℕ) :
    SSet.yonedaEquiv (SSet.const x : (Δ[n] : SSet.{u}) ⟶ nerve 𝒜) =
      (CategoryTheory.Functor.const (Fin (n + 1))).obj (nerveEquiv x) := by
  have hconst : SSet.yonedaEquiv (SSet.const x : (Δ[n] : SSet.{u}) ⟶ nerve 𝒜) =
      (nerve 𝒜).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x := by
    have h1 : (SSet.const x : (Δ[n] : SSet.{u}) ⟶ nerve 𝒜) =
        stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
      rfl
    rw [h1, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]
  rw [hconst]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {i j} hij ↦ ?_)
  rw [nerve_map_apply_map]
  have h1 : homOfLE ((SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom.monotone (leOfHom hij)) =
      𝟙 (0 : Fin 1) := Subsingleton.elim _ _
  have hx : x.map (𝟙 (0 : Fin 1)) = 𝟙 (nerveEquiv x) := x.map_id 0
  rw [h1]
  refine hx.trans ?_
  simp only [Functor.const_obj_map]
  change 𝟙 (nerveEquiv x) = eqToHom _ ≫ 𝟙 (nerveEquiv x) ≫ eqToHom _
  rw [Category.id_comp]
  exact eqToHom_conj_id _ _

private def localRightMappingSpaceStdSimplexEquiv {C : SSet.{u}} (x y : C _⦋0⦌) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) ≃
      { a : (Δ[n + 1] : SSet.{u}) ⟶ C //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const x ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const y } :=
  (rightMappingSpaceHomEquiv Δ[n] x y).trans
    (((simplicialJoinStdIso.{u} n 0).homCongr (Iso.refl C)).subtypeEquiv fun f ↦ by
      change (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ f =
        stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.const x ∧
        simplicialJoinInr Δ[n] Δ[0] ≫ f = SSet.const y) ↔
        (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫
          ((simplicialJoinStdIso.{u} n 0).inv ≫ f ≫ 𝟙 C) = SSet.const x ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫
          ((simplicialJoinStdIso.{u} n 0).inv ≫ f ≫ 𝟙 C) = SSet.const y)
      rw [← simplicialJoinStdIso_inl, ← simplicialJoinStdIso_inr]
      simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, SSet.comp_const])

private def nerveRightMappingOfHom {𝒜 : Type u} [SmallCategory 𝒜]
    (x y : (nerve 𝒜) _⦋0⦌) (n : ℕ) (φ : nerveEquiv x ⟶ nerveEquiv y) :
    { a : (Δ[n + 1] : SSet.{u}) ⟶ nerve 𝒜 //
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const x ∧
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const y } := by
  let F : (nerve 𝒜) _⦋n + 1⦌ := nerveRightMappingArrow x y n φ
  refine ⟨SSet.yonedaEquiv.symm F, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, yonedaEquiv_const_nerve]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
    · have hne : (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i ≠ Fin.last (n + 1) := by
        rw [augmentedInl'_eval]; exact Fin.castSucc_ne_last i
      rw [nerve_map_apply_obj]
      simp [F, nerveRightMappingArrow, hne]
    · have hne_i : (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom i ≠ Fin.last (n + 1) := by
        rw [augmentedInl'_eval]; exact Fin.castSucc_ne_last i
      have hne_j : (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom j ≠ Fin.last (n + 1) := by
        rw [augmentedInl'_eval]; exact Fin.castSucc_ne_last j
      rw [nerve_map_apply_map]
      simp only [F, nerveRightMappingArrow, hne_i, hne_j, dite_false, Functor.const_obj_map]
      dsimp only [Functor.const_obj_obj]
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, yonedaEquiv_const_nerve]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      rw [nerve_map_apply_obj]
      simp [F, nerveRightMappingArrow, augmentedInr'_eval]
    · have hi0 : i = 0 := Fin.eq_zero i
      have hj0 : j = 0 := Fin.eq_zero j
      subst hi0; subst hj0
      rw [nerve_map_apply_map]
      simp only [F, nerveRightMappingArrow, augmentedInr'_eval, dite_true, Functor.const_obj_map]
      dsimp only [Functor.const_obj_obj]
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm

/-- For any small category `𝒜` and objects `x, y`, an `n`-simplex of `rightMappingSpace x y` in
`nerve 𝒜` is uniquely determined by a single morphism `nerveEquiv x ⟶ nerveEquiv y` in `𝒜`. -/
private def nerveRightMappingSpaceEquiv {𝒜 : Type u} [SmallCategory 𝒜]
    (x y : (nerve 𝒜) _⦋0⦌) (n : ℕ) :
    ((rightMappingSpace (C := nerve 𝒜) x y) _⦋n⦌) ≃ (nerveEquiv x ⟶ nerveEquiv y) := by
  refine SSet.yonedaEquiv.symm.trans ((localRightMappingSpaceStdSimplexEquiv x y n).trans
    ⟨nerveRightMappingToHom x y n, nerveRightMappingOfHom x y n, ?_, ?_⟩)
  · intro a
    apply Subtype.ext
    apply SSet.yonedaEquiv.injective
    let F : ComposableArrows 𝒜 (n + 1) := SSet.yonedaEquiv a.val
    have hF_inl : (nerve 𝒜).map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).op F =
        (CategoryTheory.Functor.const (Fin (n + 1))).obj (nerveEquiv x) :=
      ((yonedaEquiv_stdSimplex_map_comp _ a.val).symm.trans
        (congrArg SSet.yonedaEquiv a.property.1)).trans (yonedaEquiv_const_nerve x n)
    have hF_inr : (nerve 𝒜).map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).op F =
        (CategoryTheory.Functor.const (Fin 1)).obj (nerveEquiv y) :=
      ((yonedaEquiv_stdSimplex_map_comp _ a.val).symm.trans
        (congrArg SSet.yonedaEquiv a.property.2)).trans (yonedaEquiv_const_nerve y 0)
    have hObj (i : Fin (n + 2)) :
        (nerveRightMappingArrow x y n (nerveRightMappingToHom x y n a)).obj i = F.obj i := by
      change (if i = Fin.last (n + 1) then nerveEquiv y else nerveEquiv x) = F.obj i
      by_cases hi : i = Fin.last (n + 1)
      · subst hi
        have h := congrArg (fun G : ComposableArrows 𝒜 0 ↦ G.obj 0) hF_inr
        rw [nerve_map_apply_obj, augmentedInr'_eval] at h
        simp only [ite_true]
        exact h.symm
      · have hlt : i.val < n + 1 := by
          have := i.isLt; have : i.val ≠ n + 1 := fun h ↦ hi (Fin.ext h); omega
        let i' : Fin (n + 1) := ⟨i.val, hlt⟩
        have hi' : i'.castSucc = i := Fin.ext rfl
        have h := congrArg (fun G : ComposableArrows 𝒜 n ↦ G.obj i') hF_inl
        rw [nerve_map_apply_obj, augmentedInl'_eval, hi'] at h
        simp only [hi, ite_false]
        exact h.symm
    let G : ComposableArrows 𝒜 (n + 1) :=
      nerveRightMappingArrow x y n (nerveRightMappingToHom x y n a)
    let G' : (nerve 𝒜) _⦋n + 1⦌ := G
    have hApp : SSet.yonedaEquiv (SSet.yonedaEquiv.symm G') = G' := Equiv.apply_symm_apply _ _
    refine hApp.trans ?_
    change G = F
    refine CategoryTheory.Functor.ext hObj fun i j hij ↦ ?_
    by_cases hj : j = Fin.last (n + 1)
    · by_cases hi : i = Fin.last (n + 1)
      · subst hi; subst hj
        have : hij = 𝟙 _ := Subsingleton.elim _ _
        subst this
        simp only [G.map_id, F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · subst hj
        have hlt : i.val < n + 1 := by
          have := i.isLt; have : i.val ≠ n + 1 := fun h ↦ hi (Fin.ext h); omega
        let i' : Fin (n + 1) := ⟨i.val, hlt⟩
        have hM := CategoryTheory.Functor.congr_hom hF_inl (homOfLE (Fin.le_last i'))
        rw [nerve_map_apply_map] at hM
        have hle : i ≤ (Fin.last n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        have hStep : ∃ h : F.obj i = F.obj (Fin.last n).castSucc, F.map (homOfLE hle) = eqToHom h := by
          have heq1 : homOfLE ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom.monotone
              (leOfHom (homOfLE (Fin.le_last i')))) =
              eqToHom (by rw [augmentedInl'_eval]; rfl) ≫ homOfLE hle ≫
              eqToHom (by rw [augmentedInl'_eval]) := Subsingleton.elim _ _
          rw [heq1, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map] at hM
          simp only [Functor.const_obj_map] at hM
          exact ⟨_, map_eq_eqToHom_of_conj_id hM⟩
        obtain ⟨hEqStep, hStep⟩ := hStep
        have hComp : F.map hij =
            F.map (homOfLE hle) ≫ F.map (homOfLE (Fin.le_last (Fin.last n).castSucc)) := by
          rw [← F.map_comp]; congr 1
        rw [hComp, hStep]
        have hEqG : G.map hij =
            eqToHom (by simp [G, nerveRightMappingArrow, hi] : G.obj i = nerveEquiv x) ≫
            nerveRightMappingToHom x y n a ≫
            eqToHom (by simp [G, nerveRightMappingArrow] : nerveEquiv y = G.obj (Fin.last (n + 1))) := by
          simp [G, nerveRightMappingArrow, hi]
        rw [hEqG]
        exact eqToHom_conj_left_eq (F.map (homOfLE (Fin.le_last (Fin.last n).castSucc)))
          _ _ _ _ _ _ _
    · have hi : i ≠ Fin.last (n + 1) := fun h ↦
        hj (le_antisymm (Fin.le_last _) (h ▸ leOfHom hij))
      have hlt_i : i.val < n + 1 := by
        have := i.isLt; have : i.val ≠ n + 1 := fun h ↦ hi (Fin.ext h); omega
      have hlt_j : j.val < n + 1 := by
        have := j.isLt; have : j.val ≠ n + 1 := fun h ↦ hj (Fin.ext h); omega
      let i' : Fin (n + 1) := ⟨i.val, hlt_i⟩
      let j' : Fin (n + 1) := ⟨j.val, hlt_j⟩
      have hM := CategoryTheory.Functor.congr_hom hF_inl (homOfLE (show i' ≤ j' from leOfHom hij))
      rw [nerve_map_apply_map] at hM
      have heq1 : homOfLE ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom.monotone
          (leOfHom (homOfLE (show i' ≤ j' from leOfHom hij)))) =
          eqToHom (by rw [augmentedInl'_eval]; rfl) ≫ hij ≫
          eqToHom (by rw [augmentedInl'_eval]; rfl) := Subsingleton.elim _ _
      rw [heq1, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map] at hM
      simp only [Functor.const_obj_map] at hM
      have hFij : ∃ h : F.obj i = F.obj j, F.map hij = eqToHom h :=
        ⟨_, map_eq_eqToHom_of_conj_id hM⟩
      obtain ⟨hEqF, hFij⟩ := hFij
      rw [hFij]
      have hEqG : G.map hij = eqToHom (by simp [G, nerveRightMappingArrow, hi, hj]) := by
        simp [G, nerveRightMappingArrow, hi, hj]
      rw [hEqG]
      exact eqToHom_triple _ _ _ _
  · intro φ
    dsimp only [nerveRightMappingToHom, nerveRightMappingOfHom]
    let G : (nerve 𝒜) _⦋n + 1⦌ := nerveRightMappingArrow x y n φ
    have hApp : SSet.yonedaEquiv (SSet.yonedaEquiv.symm G) = G := Equiv.apply_symm_apply _ _
    have hH := CategoryTheory.Functor.congr_hom hApp (homOfLE (Fin.le_last (Fin.last n).castSucc))
    have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last (Fin.last n)
    change eqToHom _ ≫ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm G)).map _ ≫ eqToHom _ = φ
    rw [hH]
    have hG : G.map (homOfLE (Fin.le_last (Fin.last n).castSucc)) =
        eqToHom (by simp [G, nerveRightMappingArrow, hne]) ≫ φ ≫
        eqToHom (by simp [G, nerveRightMappingArrow]) := by
      simp [G, nerveRightMappingArrow, hne]
    rw [hG]
    refine (eqToHom_conj_triple_id φ _ _ _ _ _ _ rfl rfl).trans ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A functor equivalence between small categories induces a categorical equivalence on nerves. -/
theorem isCategoricalEquivalence_nerveMap_of_isEquivalence
    {𝒜 ℬ : Type u} [SmallCategory 𝒜] [SmallCategory ℬ]
    (F : 𝒜 ⥤ ℬ) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    (nerveMap F)).2
  constructor
  · have hnat := (nerveAdjunction.counit.naturality (F.toCatHom)).symm
    have hnat' : (nerveAdjunction.counit.app (Cat.of 𝒜)).toFunctor ⋙ F =
        SSet.mapHomotopyCategory (nerveMap F) ⋙ (nerveAdjunction.counit.app (Cat.of ℬ)).toFunctor :=
      congrArg Cat.Hom.toFunctor hnat
    let eA := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of 𝒜)))
    let eB := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of ℬ)))
    refine ⟨fun y ↦ ?_⟩
    let x := eA.inverse.obj (F.objPreimage (eB.functor.obj y))
    refine ⟨x, ⟨eB.functor.preimageIso ?_⟩⟩
    have hEq : eB.functor.obj ((SSet.mapHomotopyCategory (nerveMap F)).obj x) =
        F.obj (eA.functor.obj x) :=
      (congrArg (fun (G : (nerve 𝒜).HomotopyCategory ⥤ ℬ) ↦ G.obj x) hnat').symm
    exact eqToIso hEq ≪≫ F.mapIso (eA.counitIso.app _) ≪≫ F.objObjPreimageIso (eB.functor.obj y)
  · intro x y
    have hIso : IsIso (rightMappingSpaceMap (nerveMap F) x y) := by
      apply (NatTrans.isIso_iff_isIso_app _).2
      rintro ⟨⟨n⟩⟩
      apply (isIso_iff_bijective _).2
      let eA := nerveRightMappingSpaceEquiv x y n
      let eB := nerveRightMappingSpaceEquiv
        ((nerveMap F).app (op ⦋0⦌) x) ((nerveMap F).app (op ⦋0⦌) y) n
      have hcomm : ∀ s : (rightMappingSpace x y) _⦋n⦌,
          eB ((rightMappingSpaceMap (nerveMap F) x y).app (op ⦋n⦌) s) = F.map (eA s) := by
        intro s
        have hStdVal : ∀ {Z : SSet.{u}} (u v : Z _⦋0⦌) (g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace u v),
            (localRightMappingSpaceStdSimplexEquiv u v n g).val =
              (simplicialJoinStdIso.{u} n 0).inv ≫ (rightMappingSpaceHomEquiv Δ[n] u v g).val := by
          intro Z u v g
          simp only [localRightMappingSpaceStdSimplexEquiv, Equiv.trans_apply,
            Equiv.subtypeEquiv_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
        have hVal : (localRightMappingSpaceStdSimplexEquiv
              ((nerveMap F).app (op ⦋0⦌) x) ((nerveMap F).app (op ⦋0⦌) y) n
              (SSet.yonedaEquiv.symm ((rightMappingSpaceMap (nerveMap F) x y).app (op ⦋n⦌) s))).val =
            (localRightMappingSpaceStdSimplexEquiv x y n (SSet.yonedaEquiv.symm s)).val ≫
              nerveMap F := by
          rw [← SSet.yonedaEquiv_symm_comp, hStdVal, hStdVal,
            rightMappingSpaceMap_homEquiv (nerveMap F) x y (SSet.yonedaEquiv.symm s),
            Category.assoc]
        dsimp only [eA, eB, nerveRightMappingSpaceEquiv, Equiv.trans_apply, nerveRightMappingToHom]
        have hY : SSet.yonedaEquiv
            (localRightMappingSpaceStdSimplexEquiv
              ((nerveMap F).app (op ⦋0⦌) x) ((nerveMap F).app (op ⦋0⦌) y) n
              (SSet.yonedaEquiv.symm ((rightMappingSpaceMap (nerveMap F) x y).app (op ⦋n⦌) s))).val =
            (SSet.yonedaEquiv (localRightMappingSpaceStdSimplexEquiv x y n
              (SSet.yonedaEquiv.symm s)).val) ⋙ F := by
          rw [hVal, SSet.yonedaEquiv_comp]; rfl
        have hH := CategoryTheory.Functor.congr_hom hY (homOfLE (Fin.le_last (Fin.last n).castSucc))
        change eqToHom _ ≫ _ ≫ eqToHom _ = F.map (eqToHom _ ≫ _ ≫ eqToHom _)
        rw [hH]
        exact functor_map_eqToHom_conj2 F _ _ _ _ _ _ _
      have hbi : Function.Bijective (fun φ : nerveEquiv x ⟶ nerveEquiv y ↦ F.map φ) :=
        (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective
      have : ((rightMappingSpaceMap (nerveMap F) x y).app (op ⦋n⦌) :
          (rightMappingSpace x y) _⦋n⦌ → _) = eB.symm ∘ (fun φ ↦ F.map φ) ∘ eA := by
        funext s; exact eB.injective (by simp only [Function.comp_apply, Equiv.apply_symm_apply]; exact hcomm s)
      rw [this]
      exact eB.symm.bijective.comp (hbi.comp eA.bijective)
    have hShIso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (nerveMap F) x y) := by
      have hsq := rightMappingSpaceIso_naturality (nerveMap F) x y
      have : LeanFormalizations.Quasicategories.rightMappingSpaceMap (nerveMap F) x y =
          (rightMappingSpaceIso x y).inv ≫ rightMappingSpaceMap (nerveMap F) x y ≫
            (rightMappingSpaceIso _ _).hom := by
        rw [hsq, Iso.inv_hom_id_assoc]
      rw [this]
      infer_instance
    exact hasSimplicialHomotopyInverse_of_isIso _

/-- **HTT Notation 5.5.6.2.** For any ∞-category `C`, the nerve-adjunction unit
`τ≤0 C ⟶ nerve (Disc(C))` is a categorical equivalence (via Propositions 2.3.4.18 and 2.3.4.5). -/
theorem isCategoricalEquivalence_truncatedObjects_zero_nerveUnit
    (C : SSet.{u}) [C.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence
      (nerveAdjunction.unit.app (truncatedObjects 0 C : SSet.{u})) := by
  let T : SSet.{u} := truncatedObjects 0 C
  have hT : ∀ x y : T _⦋0⦌, IsHomotopyTruncated (1 - 1) (rightMappingSpace x y) := by
    intro x y
    simpa only [sub_self] using isTruncatedObject_in_truncatedObjects 0 y x
  obtain ⟨D, f, hD, hf⟩ := ((tfae_categoricalEquivalence_isNCategory (C := T) (n := 1)
    (by norm_num)).out 3 2).1 hT
  have : D.Quasicategory := hD.quasicategory
  have hUnitD : IsIso (nerveAdjunction.unit.app D) := hD.isIso_nerveAdjunction_unit
  have hMapEq : (SSet.mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  have hNerveMap : SimplicialMap.IsCategoricalEquivalence
      (nerveMap (SSet.mapHomotopyCategory f)) :=
    isCategoricalEquivalence_nerveMap_of_isEquivalence (SSet.mapHomotopyCategory f)
  have hnat : f ≫ nerveAdjunction.unit.app T =
      nerveAdjunction.unit.app D ≫ nerveMap (SSet.mapHomotopyCategory f) :=
    nerveAdjunction.unit.naturality f
  have hUnitD_ce : SimplicialMap.IsCategoricalEquivalence (nerveAdjunction.unit.app D) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.of_isIso _)
  have hcomp : SimplicialMap.IsCategoricalEquivalence (f ≫ nerveAdjunction.unit.app T) := by
    rw [hnat]
    exact hUnitD_ce.comp hNerveMap
  exact hf.of_precomp hcomp

/-! ### Section 4: Lemma 5.5.6.3 (boundary extension characterization) -/

private theorem boundaryPoint_last_eq_boundaryLastVertex (m : ℕ) :
    CoherentNerveBoundaryFillers.boundaryPoint.{u} m (Fin.last (m + 1)) =
      boundaryLastVertex m := by
  have h1 := RealizedCoherentBoundary.boundaryVertex_label.{u} m (Fin.last (m + 1))
  rw [CoherentNerveBoundaryFillers.boundaryVertex_eq_unitVertex] at h1
  have h2 : (coherentBoundaryToThickening.{u} m).obj
      (EndpointChain.unitVertex
        (CoherentNerveBoundaryFillers.boundaryPoint.{u} m (Fin.last (m + 1)))) =
      (⟨ULift.up ((CoherentNerveBoundaryFillers.boundaryPoint.{u} m (Fin.last (m + 1))).val 0)⟩ :
        cosimplicialThickening.obj ⦋m + 1⦌) := by
    have hcomp : CoherentBoundary.fromCoherentBoundary.{u} m ≫ CoherentBoundary.pathInclusion.{u} m =
        coherentBoundaryToThickening.{u} m := CoherentBoundary.fromCoherentBoundary_comp m
    have hobj := congrArg (fun F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶
        cosimplicialThickening.obj ⦋m + 1⦌ ↦
      F.obj (EndpointChain.unitVertex
        (CoherentNerveBoundaryFillers.boundaryPoint.{u} m (Fin.last (m + 1))))) hcomp.symm
    refine hobj.trans ?_
    change (CoherentBoundary.pathInclusion.{u} m).obj
      ((CoherentBoundary.fromCoherentBoundary.{u} m).obj _) = _
    rw [CoherentBoundary.fromCoherentBoundary_unitVertex]
    rfl
  have hval : (CoherentNerveBoundaryFillers.boundaryPoint.{u} m (Fin.last (m + 1))).val 0 =
      Fin.last (m + 1) :=
    congrArg (fun v : cosimplicialThickening.obj ⦋m + 1⦌ ↦ v.as.down) (h2.symm.trans h1)
  apply Subtype.ext
  apply stdSimplex.ext
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  exact hval.trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (Fin.last (m + 1))).symm

private theorem const_app_zero {X C : SSet.{u}} (x : C _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const x : X ⟶ C).app (op ⦋0⦌) v = x := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  exact h

private theorem boundary_one_const {n : ℕ} (s : (∂Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) :
    s.val i = s.val 0 := by
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.prop
  have hi : s.val i ≠ k := fun h ↦ hk ⟨i, h⟩
  have h0 : s.val 0 ≠ k := fun h ↦ hk ⟨0, h⟩
  omega

/-- The map `∂Δ[1] ⟶ C` sending vertex `0` to `d` and vertex `1` to `c`. -/
private def boundaryOnePair {C : SSet.{u}} (d c : C _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ C where
  app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun s ↦
    if s.val 0 = 0 then (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋n⦌) s.val
    else (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋n⦌) s.val
  naturality := by
    intro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
    ext s
    have hEq : ((∂Δ[1] : SSet.{u}).map f s).val 0 = s.val 0 := by
      change s.val (f.unop.toOrderHom 0) = s.val 0
      exact boundary_one_const s (f.unop.toOrderHom 0)
    change (if ((∂Δ[1] : SSet.{u}).map f s).val 0 = 0 then _ else _) =
      C.map f (if s.val 0 = 0 then _ else _)
    rw [hEq]
    split_ifs
    · exact (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C).naturality_apply f s.val
    · exact (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C).naturality_apply f s.val

private theorem boundaryOnePair_last {C : SSet.{u}} (d c : C _⦋0⦌) :
    (boundaryOnePair d c).app (op ⦋0⦌) (boundaryLastVertex 0) = c := by
  have h1 : (boundaryLastVertex.{u} 0).val 0 = 1 := by
    change (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) 0 = 1
    exact stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)
  change (if (boundaryLastVertex.{u} 0).val 0 = 0 then
    (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) (boundaryLastVertex.{u} 0).val
    else (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) (boundaryLastVertex.{u} 0).val) = c
  rw [h1]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
  exact const_app_zero c _

private theorem boundaryOnePair_extension_endpoints {C : SSet.{u}} {d c : C _⦋0⦌}
    {g : (Δ[1] : SSet.{u}) ⟶ C} (hg : (boundary 1).ι ≫ g = boundaryOnePair d c) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ g = SSet.const d ∧
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ g = SSet.const c := by
  have hinl : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext; ext i
    have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [augmentedInl'_eval]; rfl
  have hinr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; ext i
    have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [augmentedInr'_eval]; rfl
  constructor
  · rw [hinl]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hfac : stdSimplex.δ (1 : Fin 2) ≫ g = boundary.ι (1 : Fin 2) ≫ boundaryOnePair d c := by
      rw [← hg, ← Category.assoc, boundary.ι_ι]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) = d
    rw [hfac]
    let v0 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      (boundary.ι (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have h0 : v0.val 0 = 0 := rfl
    change (if v0.val 0 = 0
      then (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) v0.val
      else (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) v0.val) = d
    rw [h0]
    simp only [↓reduceIte]
    exact const_app_zero d v0.val
  · rw [hinr]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hfac : stdSimplex.δ (0 : Fin 2) ≫ g = boundary.ι (0 : Fin 2) ≫ boundaryOnePair d c := by
      rw [← hg, ← Category.assoc, boundary.ι_ι]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g) = c
    rw [hfac]
    let v1 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      (boundary.ι (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have h1 : v1.val 0 = 1 := rfl
    change (if v1.val 0 = 0
      then (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) v1.val
      else (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) v1.val) = c
    rw [h1]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact const_app_zero c v1.val

private theorem joinApex_eq_boundaryLastVertex (j : ℕ) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (∂Δ[j + 1] : SSet.{u}) Δ[0] ≫
        LeanFormalizations.Quasicategories.suffixPointJoinBoundaryToBoundary j =
      SSet.const (boundaryLastVertex (j + 1)) := by
  apply (cancel_mono (boundary (j + 2)).ι).1
  rw [Category.assoc, LeanFormalizations.Quasicategories.suffixPointJoinBoundaryToBoundary_ι,
    ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.id_comp, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.const_comp, SSet.yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  change (AugmentedSimplexCategory.inr' ⦋j + 1⦌ ⦋0⦌).toOrderHom 0 =
    (stdSimplex.obj₀Equiv.{u}.symm (Fin.last (j + 2))) 0
  rw [augmentedInr'_eval]
  exact (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (Fin.last (j + 2))).symm

/-- **HTT Lemma 5.5.6.3.** Let `C` be an ∞-category, `k : ℤ` (in particular `k ≥ -2`), and
`c : C _⦋0⦌`. Then `c` is `k`-truncated if and only if for every `m : ℕ` with
`k + 3 ≤ (m + 1 : ℤ)` and every map `f : ∂Δ[m + 1] ⟶ C` sending the final vertex to `c`,
there exists an extension `g : Δ[m + 1] ⟶ C` with `(boundary (m + 1)).ι ≫ g = f`. -/
theorem isTruncatedObject_iff_exists_boundary_extension
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ} {c : C _⦋0⦌} :
    IsTruncatedObject k c ↔
      ∀ (m : ℕ), k + 3 ≤ ((m + 1 : ℕ) : ℤ) →
        ∀ f : (∂Δ[m + 1] : SSet.{u}) ⟶ C,
          f.app (op ⦋0⦌) (boundaryLastVertex m) = c →
          ∃ g : (Δ[m + 1] : SSet.{u}) ⟶ C, (boundary (m + 1)).ι ≫ g = f := by
  constructor
  · intro hc m hm f hf
    let T := topologicalCoherentRealization.obj C
    let D := cgSingularEnrichmentFunctor.obj T
    let e : C ⟶ simplicialNerveFunctor.obj D :=
      topologicalCoherentRealizationAdjunction.unit.app C
    have he_ce : SimplicialMap.IsCategoricalEquivalence e :=
      topologicalCoherentRealizationUnit_isCategoricalEquivalence C
    have he : categoricalEquivalences e := he_ce.categoricalEquivalences
    have : (simplicialNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory T
    have hcD : IsTruncatedObject k (e.app (op ⦋0⦌) c) :=
      (isTruncatedObject_iff_of_categoricalEquivalence (k := k) he c).2 hc
    let f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := f ≫ e
    let a : D := (CoherentNerveBoundaryFillers.boundaryAdjunct f₀).obj
      (RealizedCoherentBoundary.boundaryVertex m 0)
    let b : D := (CoherentNerveBoundaryFillers.boundaryAdjunct f₀).obj
      (RealizedCoherentBoundary.boundaryVertex m (Fin.last (m + 1)))
    have hb : b = coherentNerveVertexEquiv D (e.app (op ⦋0⦌) c) := by
      have h1 := CoherentNerveBoundaryFillers.boundaryAdjunct_obj f₀ (Fin.last (m + 1))
      rw [boundaryPoint_last_eq_boundaryLastVertex] at h1
      have h2 : f₀.app (op ⦋0⦌) (boundaryLastVertex m) = e.app (op ⦋0⦌) c := by
        change e.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex m)) = _
        rw [hf]
      rw [h2] at h1
      exact h1.trans (coherentNerveVertexEquiv_eval (e.app (op ⦋0⦌) c)).symm
    obtain ⟨x, hx⟩ := (coherentNerveVertexEquiv D).surjective a
    have hKan : (CoherentNerveBoundaryFillers.endpointHom f₀).KanComplex :=
      singularEnrichmentHom_kanComplex T a b
    have hTrHom : IsHomotopyTruncated k (CoherentNerveBoundaryFillers.endpointHom f₀) := by
      change IsHomotopyTruncated k (a ⟶[SSet.{u}] b)
      rw [← hx, hb]
      have : (coherentNerveVertexEquiv D x ⟶[SSet.{u}]
          coherentNerveVertexEquiv D (e.app (op ⦋0⦌) c)).KanComplex :=
        singularEnrichmentHom_kanComplex T _ _
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (coherentNerveRightMappingComposite_geometricWeakEquivalence x (e.app (op ⦋0⦌) c)) k).1
        ((isHomotopyTruncated_iff_of_geometricWeakEquivalence
          (coherentRightMappingProjection_geometricWeakEquivalence _) k).2 (hcD x))
    obtain ⟨p, hp⟩ := hTrHom.exists_simplicialCube_extension m (by omega)
      (CoherentNerveBoundaryFillers.endpointBoundaryMap f₀)
    let filler := (CoherentNerveBoundaryFillers.fillerEquiv f₀).symm ⟨p, hp⟩
    exact (exists_extension_iff_of_categoricalEquivalence (boundary (m + 1)).ι he f).2
      ⟨filler.val, filler.prop⟩
  · intro hExt d
    have : (rightMappingSpace d c).KanComplex := rightMappingSpace_kanComplex d c
    rw [isHomotopyTruncated_iff_exists_simplex_extension]
    intro m hm a
    cases m with
    | zero =>
      obtain ⟨g, hg⟩ := hExt 0 (by omega) (boundaryOnePair d c) (boundaryOnePair_last d c)
      obtain ⟨h1, h2⟩ := boundaryOnePair_extension_endpoints hg
      exact ⟨(localRightMappingSpaceStdSimplexEquiv d c 0).symm ⟨g, h1, h2⟩, boundary.hom_ext₀⟩
    | succ j =>
      let B := (∂Δ[j + 1] : SSet.{u})
      let D := (Δ[j + 1] : SSet.{u})
      let P := (Δ[0] : SSet.{u})
      let ι := (boundary (j + 1)).ι
      let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
      let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (j + 1) 0
      let po := LeanFormalizations.Quasicategories.suffixPointJoinBoundary_isPushout.{u} j
      let fJ := rightMappingSpaceHomEquiv B d c a
      have agree : LeanFormalizations.Quasicategories.simplicialJoinInl B P ≫ fJ.val =
          ι ≫ (SSet.const d : D ⟶ C) :=
        fJ.property.1.trans (SSet.comp_const ι d).symm
      let b := po.desc fJ.val (SSet.const d) agree
      have hb_last : b.app (op ⦋0⦌) (boundaryLastVertex (j + 1)) = c := by
        have hcomp : (SSet.const (boundaryLastVertex (j + 1)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ b =
            SSet.const c := by
          rw [← joinApex_eq_boundaryLastVertex j, Category.assoc]
          have hinl : LeanFormalizations.Quasicategories.suffixPointJoinBoundaryToBoundary j ≫ b =
              fJ.val := po.inl_desc _ _ _
          rw [hinl]
          exact fJ.property.2
        have hv := congrArg SSet.yonedaEquiv hcomp
        rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hv
        exact hv
      obtain ⟨l, hl⟩ := hExt (j + 1) (by omega) b hb_last
      let lJoin := e.hom ≫ l
      have hbase : LeanFormalizations.Quasicategories.simplicialJoinInl D P ≫ lJoin = SSet.const d := by
        have eq := (LeanFormalizations.Quasicategories.suffixPointJoinBaseToBoundary_ι.{u} j).trans
          (LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base (j + 1)).symm
        rw [← Category.assoc, ← eq, Category.assoc, hl]
        exact po.inr_desc _ _ _
      have hjoin : J ≫ lJoin = fJ.val := by
        rw [← Category.assoc,
          ← LeanFormalizations.Quasicategories.suffixPointJoinBoundaryToBoundary_ι,
          Category.assoc, hl]
        exact po.inl_desc _ _ _
      have htarget : LeanFormalizations.Quasicategories.simplicialJoinInr D P ≫ lJoin = SSet.const c := by
        have eq := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality ι (𝟙 P)
        rw [Category.id_comp] at eq
        rw [← eq, Category.assoc, hjoin]
        exact fJ.property.2
      refine ⟨(rightMappingSpaceHomEquiv D d c).symm ⟨lJoin, hbase, htarget⟩, ?_⟩
      apply (rightMappingSpaceHomEquiv B d c).injective
      apply Subtype.ext
      rw [rightMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
      exact hjoin

/-! ### Section 5: Proposition 5.5.6.5 (stability under limits) -/

private theorem simplicialOvercategoryFiberRestrict_id
    {A C : SSet.{u}} (p : A ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiberRestrict (p := p) (r := p) (𝟙 A) (Category.id_comp p) x =
      𝟙 (simplicialOvercategoryFiber p x) := by
  apply (simplicialOvercategoryFiberHomEquiv p x _).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialOvercategoryFiberRestrict _ _ x),
    simplicialOvercategoryFiberHomEquiv_restrict,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem simplicialOvercategoryFiberRestrict_comp
    {A B D C : SSet.{u}} {pD : D ⟶ C} {pB : B ⟶ C} {pA : A ⟶ C}
    (i : A ⟶ B) (j : B ⟶ D) (hj : j ≫ pD = pB) (hi : i ≫ pB = pA)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiberRestrict j hj x ≫ simplicialOvercategoryFiberRestrict i hi x =
      simplicialOvercategoryFiberRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) x := by
  apply (simplicialOvercategoryFiberHomEquiv pA x _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict j hj x),
    simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict (i ≫ j) _ x),
    simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]

/-- The contravariant diagram of strict overcategory fibers induced by a cocone of diagram shapes. -/
private def simplicialOvercategoryFiberDiagram {J : Type v} [Category.{w} J]
    (D : J ⥤ SSet.{u}) (c : Cocone D) {C : SSet.{u}} (p : c.pt ⟶ C) (d : C _⦋0⦌) :
    Jᵒᵖ ⥤ SSet.{u} where
  obj j := simplicialOvercategoryFiber (c.ι.app j.unop ≫ p) (SSet.const d)
  map f := simplicialOvercategoryFiberRestrict (D.map f.unop)
    (by rw [← Category.assoc, c.w]) (SSet.const d)
  map_id j := by
    have h1 : D.map (𝟙 j).unop = 𝟙 (D.obj j.unop) := by
      rw [unop_id, D.map_id]
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (simplicialOvercategoryFiberRestrict _ _ _),
      simplicialOvercategoryFiberHomEquiv_restrict, h1, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp {j₁ j₂ j₃} f g := by
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryFiberRestrict (D.map f.unop) _ _),
      simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryFiberRestrict (D.map (f ≫ g).unop) _ _),
      simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, unop_comp, D.map_comp]

private def simplicialOvercategoryFiberCone {J : Type v} [Category.{w} J]
    (D : J ⥤ SSet.{u}) (c : Cocone D) {C : SSet.{u}} (p : c.pt ⟶ C) (d : C _⦋0⦌) :
    Cone (simplicialOvercategoryFiberDiagram D c p d) where
  pt := simplicialOvercategoryFiber p (SSet.const d)
  π :=
    { app j := simplicialOvercategoryFiberRestrict (c.ι.app j.unop) rfl (SSet.const d)
      naturality {j₁ j₂} f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          simplicialOvercategoryFiberDiagram]
        rw [simplicialOvercategoryFiberRestrict_comp]
        apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
        apply Subtype.ext
        have h1 := simplicialOvercategoryFiberHomEquiv_restrict
          (p := p) (r := c.ι.app j₂.unop ≫ p) (c.ι.app j₂.unop) rfl (SSet.const d) (𝟙 _)
        have h2 := simplicialOvercategoryFiberHomEquiv_restrict
          (p := p) (r := c.ι.app j₂.unop ≫ p) (D.map f.unop ≫ c.ι.app j₁.unop)
          (by rw [c.w]) (SSet.const d) (𝟙 _)
        rw [Category.id_comp] at h1 h2
        rw [h1, h2, c.w] }

/-- For any colimit cocone `c` of diagram shapes preserved by `simplicialJoinUnderLeft T`,
the strict overcategory fiber `C_{/p} ×_C {d}` is the limit of the fibers over the summands. -/
private def isLimit_simplicialOvercategoryFiberCone {J : Type v} [Category.{w} J]
    (D : J ⥤ SSet.{u}) {c : Cocone D} (hc : IsColimit c)
    (hPres : ∀ T : SSet.{u}, PreservesColimitsOfShape J (simplicialJoinUnderLeft T))
    {C : SSet.{u}} (p : c.pt ⟶ C) (d : C _⦋0⦌) :
    IsLimit (simplicialOvercategoryFiberCone D c p d) := by
  let sUnder (s : Cone (simplicialOvercategoryFiberDiagram D c p d)) :
      Cocone (D ⋙ simplicialJoinUnderLeft s.pt) :=
    { pt := Under.mk (stdSimplex.isTerminalObj₀.from s.pt ≫ SSet.const d : s.pt ⟶ C)
      ι :=
        { app := fun j ↦
            Under.homMk (simplicialOvercategoryFiberHomEquiv (c.ι.app j ≫ p) (SSet.const d) s.pt
              (s.π.app (op j))).val
              (simplicialOvercategoryFiberHomEquiv (c.ι.app j ≫ p) (SSet.const d) s.pt
                (s.π.app (op j))).property.1
          naturality := fun {j₁ j₂} f ↦ by
            apply Under.UnderMorphism.ext
            have hw := s.w f.op
            change s.π.app (op j₂) ≫ simplicialOvercategoryFiberRestrict (D.map f) _ _ =
              s.π.app (op j₁) at hw
            have hval := congrArg (fun g : s.pt ⟶ simplicialOvercategoryFiber (c.ι.app j₁ ≫ p) (SSet.const d) ↦
              (simplicialOvercategoryFiberHomEquiv (c.ι.app j₁ ≫ p) (SSet.const d) s.pt g).val) hw
            have hres := simplicialOvercategoryFiberHomEquiv_restrict
              (p := c.ι.app j₂ ≫ p) (r := c.ι.app j₁ ≫ p) (D.map f)
              (by rw [← Category.assoc, c.w]) (SSet.const d) (s.π.app (op j₂))
            change simplicialJoinBifunctor.map (𝟙 s.pt ×ₘ D.map f) ≫
              (simplicialOvercategoryFiberHomEquiv (c.ι.app j₂ ≫ p) (SSet.const d) s.pt
                (s.π.app (op j₂))).val =
              (simplicialOvercategoryFiberHomEquiv (c.ι.app j₁ ≫ p) (SSet.const d) s.pt
                (s.π.app (op j₁))).val ≫ 𝟙 C
            rw [Category.comp_id]
            exact hres.symm.trans hval } }
  let hcT (T : SSet.{u}) : IsColimit ((simplicialJoinUnderLeft T).mapCocone c) :=
    letI : PreservesColimitsOfShape J (simplicialJoinUnderLeft T) := hPres T
    isColimitOfPreserves (simplicialJoinUnderLeft T) hc
  have hInr (s : Cone (simplicialOvercategoryFiberDiagram D c p d)) :
      simplicialJoinInr s.pt c.pt ≫ ((hcT s.pt).desc (sUnder s)).right = p := by
    let F := (hcT s.pt).desc (sUnder s)
    apply hc.hom_ext
    intro j
    have hfac := congrArg Under.Hom.right ((hcT s.pt).fac (sUnder s) j)
    have hnat : simplicialJoinInr s.pt (D.obj j) ≫
        simplicialJoinBifunctor.map (𝟙 s.pt ×ₘ c.ι.app j) =
        c.ι.app j ≫ simplicialJoinInr s.pt c.pt :=
      simplicialJoinInr_naturality (𝟙 s.pt) (c.ι.app j)
    have hStep : c.ι.app j ≫ simplicialJoinInr s.pt c.pt ≫ F.right =
        simplicialJoinInr s.pt (D.obj j) ≫
          (((simplicialJoinUnderLeft s.pt).mapCocone c).ι.app j ≫ F).right := by
      calc c.ι.app j ≫ simplicialJoinInr s.pt c.pt ≫ F.right
          = (c.ι.app j ≫ simplicialJoinInr s.pt c.pt) ≫ F.right := (Category.assoc _ _ _).symm
        _ = (simplicialJoinInr s.pt (D.obj j) ≫
              simplicialJoinBifunctor.map (𝟙 s.pt ×ₘ c.ι.app j)) ≫ F.right :=
            congrArg (· ≫ F.right) hnat.symm
        _ = simplicialJoinInr s.pt (D.obj j) ≫
              (((simplicialJoinUnderLeft s.pt).mapCocone c).ι.app j ≫ F).right :=
            Category.assoc _ _ _
    exact hStep.trans ((congrArg (simplicialJoinInr s.pt (D.obj j) ≫ ·) hfac).trans
      (simplicialOvercategoryFiberHomEquiv (c.ι.app j ≫ p) (SSet.const d) s.pt
        (s.π.app (op j))).property.2)
  refine
    { lift := fun s ↦ (simplicialOvercategoryFiberHomEquiv p (SSet.const d) s.pt).symm
        ⟨((hcT s.pt).desc (sUnder s)).right, Under.w ((hcT s.pt).desc (sUnder s)), hInr s⟩
      fac := fun s j ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · apply (simplicialOvercategoryFiberHomEquiv (c.ι.app j.unop ≫ p) (SSet.const d) s.pt).injective
    apply Subtype.ext
    have hres := simplicialOvercategoryFiberHomEquiv_restrict (p := p) (r := c.ι.app j.unop ≫ p)
      (c.ι.app j.unop) rfl (SSet.const d)
      ((simplicialOvercategoryFiberHomEquiv p (SSet.const d) s.pt).symm
        ⟨((hcT s.pt).desc (sUnder s)).right, Under.w ((hcT s.pt).desc (sUnder s)), hInr s⟩)
    refine hres.trans ?_
    rw [Equiv.apply_symm_apply]
    exact congrArg Under.Hom.right ((hcT s.pt).fac (sUnder s) j.unop)
  · apply (simplicialOvercategoryFiberHomEquiv p (SSet.const d) s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    let mUnder : (simplicialJoinUnderLeft s.pt).obj c.pt ⟶
        Under.mk (stdSimplex.isTerminalObj₀.from s.pt ≫ SSet.const d : s.pt ⟶ C) :=
      Under.homMk (simplicialOvercategoryFiberHomEquiv p (SSet.const d) s.pt m).val
        (simplicialOvercategoryFiberHomEquiv p (SSet.const d) s.pt m).property.1
    change mUnder.right = ((hcT s.pt).desc (sUnder s)).right
    refine congrArg Under.Hom.right ((hcT s.pt).uniq (sUnder s) mUnder fun j ↦ ?_)
    apply Under.UnderMorphism.ext
    have hmj := congrArg (fun g : s.pt ⟶ simplicialOvercategoryFiber (c.ι.app j ≫ p) (SSet.const d) ↦
      (simplicialOvercategoryFiberHomEquiv (c.ι.app j ≫ p) (SSet.const d) s.pt g).val) (hm (op j))
    have hres := simplicialOvercategoryFiberHomEquiv_restrict (p := p) (r := c.ι.app j ≫ p)
      (c.ι.app j) rfl (SSet.const d) m
    exact hres.symm.trans hmj

private def isTerminal_simplicialOvercategoryFiber_of_isInitial
    {E C : SSet.{u}} (hE : IsInitial E) (p : E ⟶ C) (d : C _⦋0⦌) :
    IsTerminal (simplicialOvercategoryFiber p (SSet.const d)) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ (simplicialOvercategoryFiberHomEquiv p (SSet.const d) T).symm
    ⟨(simplicialJoinRightUnitIso hE T).inv ≫ stdSimplex.isTerminalObj₀.from T ≫ SSet.const d,
      by rw [← Category.assoc, ← simplicialJoinRightUnitIso_hom hE T, Iso.hom_inv_id,
          Category.id_comp],
      hE.hom_ext _ _⟩) (fun T f ↦ ?_)
  apply (simplicialOvercategoryFiberHomEquiv p (SSet.const d) T).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply]
  apply (cancel_epi (simplicialJoinRightUnitIso hE T).hom).1
  rw [Iso.hom_inv_id_assoc, simplicialJoinRightUnitIso_hom]
  exact (simplicialOvercategoryFiberHomEquiv p (SSet.const d) T f).property.1

private theorem isHomotopyTruncated_simplicialOvercategoryFiber_stdSimplex
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ} {n : ℕ}
    (p : (Δ[n] : SSet.{u}) ⟶ C)
    (d : C _⦋0⦌)
    (hp : ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
      IsHomotopyTruncated k (rightMappingSpace d (p.app (op ⦋0⦌) v))) :
    IsHomotopyTruncated k (simplicialOvercategoryFiber p (SSet.const d)) := by
  let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  have hv0 : leftAnodyneExtensions v0 := leftAnodyneExtensions_initialVertex n
  have htriv : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := p) (r := v0 ≫ p) v0 rfl (SSet.const d)) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne v0 hv0 p (SSet.const d)
  have : (simplicialOvercategoryFiber p (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber p (SSet.const d)
  have : (simplicialOvercategoryFiber (v0 ≫ p) (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (v0 ≫ p) (SSet.const d)
  have hWeq : simplicialGeometricWeakEquivalences
      (simplicialOvercategoryFiberRestrict (p := p) (r := v0 ≫ p) v0 rfl (SSet.const d)) :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations htriv
  rw [isHomotopyTruncated_iff_of_geometricWeakEquivalence hWeq k]
  let c0 : C _⦋0⦌ := SSet.yonedaEquiv (v0 ≫ p)
  have heq : v0 ≫ p = SSet.const c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let e : simplicialOvercategoryFiber (v0 ≫ p) (SSet.const d) ≅ rightMappingSpace d c0 :=
    simplicialOvercategoryFiberCongr heq rfl
  have htr : IsHomotopyTruncated k (rightMappingSpace d c0) := by
    have hc0 : c0 = p.app (op ⦋0⦌) (SSet.yonedaEquiv v0) := SSet.yonedaEquiv_comp v0 p
    rw [hc0]
    exact hp (SSet.yonedaEquiv v0)
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e.hom) k).2 htr

private theorem isHomotopyTruncated_simplicialOvercategoryFiber_sigma
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ} {I : Type u} (A : I → SSet.{u})
    (p : (∐ A) ⟶ C) (d : C _⦋0⦌)
    (hA : ∀ i, IsHomotopyTruncated k (simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d))) :
    IsHomotopyTruncated k (simplicialOvercategoryFiber p (SSet.const d)) := by
  let c := Cofan.mk (∐ A) (Sigma.ι A)
  let hc : IsColimit c := coproductIsCoproduct A
  let hLim := isLimit_simplicialOvercategoryFiberCone (Discrete.functor A) hc
    (fun T ↦ simplicialJoinUnderLeft_preservesColimitsOfShape (Discrete I) T) p d
  let fan : Fan (fun i : I ↦ simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d)) :=
    Fan.mk (simplicialOvercategoryFiber p (SSet.const d))
      (fun i ↦ simplicialOvercategoryFiberRestrict (Sigma.ι A i) rfl (SSet.const d))
  let sCone (s : Cone (Discrete.functor fun i : I ↦
      simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d))) :
      Cone (simplicialOvercategoryFiberDiagram (Discrete.functor A) c p d) :=
    { pt := s.pt
      π :=
        { app := fun ⟨⟨i⟩⟩ ↦ s.π.app ⟨i⟩
          naturality := fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ f ↦ by
            have hij : i = j := (Discrete.eq_of_hom f.unop).symm
            subst hij
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf
            change 𝟙 s.pt ≫ s.π.app ⟨i⟩ =
              s.π.app ⟨i⟩ ≫ (simplicialOvercategoryFiberDiagram (Discrete.functor A) c p d).map
                (𝟙 (op (Discrete.mk i)))
            rw [Category.id_comp, CategoryTheory.Functor.map_id]
            exact (Category.comp_id (s.π.app ⟨i⟩)).symm } }
  let hFan : IsLimit fan :=
    { lift := fun s ↦ hLim.lift (sCone s)
      fac := fun s ⟨i⟩ ↦ hLim.fac (sCone s) (op ⟨i⟩)
      uniq := fun s m hm ↦ hLim.uniq (sCone s) m fun ⟨⟨i⟩⟩ ↦ hm ⟨i⟩ }
  let e : simplicialOvercategoryFiber p (SSet.const d) ≅
      ∏ᶜ (fun i : I ↦ simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d)) :=
    hFan.conePointUniqueUpToIso (productIsProduct _)
  have : (simplicialOvercategoryFiber p (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber p (SSet.const d)
  have (i : I) : (simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d)
  have hPi : IsHomotopyTruncated k
      (∏ᶜ (fun i : I ↦ simplicialOvercategoryFiber (Sigma.ι A i ≫ p) (SSet.const d))) :=
    isHomotopyTruncated_pi _ hA
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e.hom) k).2 hPi

private abbrev emptyInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
private theorem isHomotopyTruncated_simplicialOvercategoryFiber_skeleton
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ} (n : ℕ) (K : SSet.{u})
    (p : (skeletonOfMono (emptyInclusion K) n : SSet.{u}) ⟶ C)
    (d : C _⦋0⦌)
    (hp : ∀ v : (skeletonOfMono (emptyInclusion K) n : SSet.{u}) _⦋0⦌,
      IsHomotopyTruncated k (rightMappingSpace d (p.app (op ⦋0⦌) v))) :
    IsHomotopyTruncated k (simplicialOvercategoryFiber p (SSet.const d)) := by
  induction n generalizing K with
  | zero =>
    have hInit : IsInitial (skeletonOfMono (emptyInclusion K) 0 : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex K).isoBot.symm
    exact isHomotopyTruncated_of_isTerminal
      (isTerminal_simplicialOvercategoryFiber_of_isInitial hInit p d) k
  | succ n ih =>
    let D := (∂Δ[n] : SSet.{u})
    have ht : skeletonOfMono (emptyInclusion D) n = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
      intro m hm a _
      rw [skeletonOfMono_obj_eq_top _ hm]
      exact Set.mem_univ a
    let eD : (skeletonOfMono (emptyInclusion D) n : SSet.{u}) ≅ D :=
      Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D
    have hBoundary : ∀ (q : D ⟶ C),
        (∀ v : D _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace d (q.app (op ⦋0⦌) v))) →
        IsHomotopyTruncated k (simplicialOvercategoryFiber q (SSet.const d)) := by
      intro q hq
      have hSk := ih D (eD.hom ≫ q) (fun v ↦ hq (eD.hom.app (op ⦋0⦌) v))
      let isoFib : simplicialOvercategoryFiber q (SSet.const d) ≅
          simplicialOvercategoryFiber (eD.hom ≫ q) (SSet.const d) :=
        { hom := simplicialOvercategoryFiberRestrict eD.hom rfl (SSet.const d)
          inv := simplicialOvercategoryFiberRestrict eD.inv
            (by rw [← Category.assoc, eD.inv_hom_id, Category.id_comp]) (SSet.const d)
          hom_inv_id := by
            rw [simplicialOvercategoryFiberRestrict_comp]
            have : eD.inv ≫ eD.hom = 𝟙 _ := eD.inv_hom_id
            simpa [this] using simplicialOvercategoryFiberRestrict_id q (SSet.const d)
          inv_hom_id := by
            rw [simplicialOvercategoryFiberRestrict_comp]
            have : eD.hom ≫ eD.inv = 𝟙 _ := eD.hom_inv_id
            simpa [this] using simplicialOvercategoryFiberRestrict_id (eD.hom ≫ q) (SSet.const d) }
      have : (simplicialOvercategoryFiber q (SSet.const d)).KanComplex :=
        kanComplex_simplicialOvercategoryFiber q (SSet.const d)
      have : (simplicialOvercategoryFiber (eD.hom ≫ q) (SSet.const d)).KanComplex :=
        kanComplex_simplicialOvercategoryFiber (eD.hom ≫ q) (SSet.const d)
      have : IsIso isoFib.hom := Iso.isIso_hom isoFib
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso isoFib.hom) k).2 hSk
    let m := emptyInclusion K
    let po := (isPushout m n).flip
    have : Mono (l m n) := inferInstanceAs (Mono (Limits.Sigma.map _))
    let pStd : (∐ fun _ : Cell m n ↦ (Δ[n] : SSet.{u})) ⟶ C := b m n ≫ p
    let pSk : (skeletonOfMono m n : SSet.{u}) ⟶ C := r m n ≫ p
    let pBdry : (∐ fun _ : Cell m n ↦ D) ⟶ C := l m n ≫ pStd
    have hj : t m n ≫ pSk = pBdry := by
      dsimp only [pSk, pBdry, pStd]
      simp only [← Category.assoc]
      exact congrArg (· ≫ p) (w m n)
    have hpb := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout po
      (p := p) (pB := pStd) (pD := pSk) (pA := pBdry)
      rfl rfl rfl hj (SSet.const d)
    have hRF : IsRightFibration
        (simplicialOvercategoryFiberRestrict (p := pStd) (r := pBdry) (l m n) rfl (SSet.const d)) :=
      isRightFibration_simplicialOvercategoryFiberRestrict (p := pStd) (r := pBdry) (l m n) rfl
        (SSet.const d)
    have : (simplicialOvercategoryFiber pStd (SSet.const d)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber pStd (SSet.const d)
    have : (simplicialOvercategoryFiber pSk (SSet.const d)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber pSk (SSet.const d)
    have : (simplicialOvercategoryFiber pBdry (SSet.const d)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber pBdry (SSet.const d)
    have : (simplicialOvercategoryFiber p (SSet.const d)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber p (SSet.const d)
    have : Fibration
        (simplicialOvercategoryFiberRestrict (p := pStd) (r := pBdry) (l m n) rfl (SSet.const d)) :=
      fibration_of_isRightFibration_of_kanComplex _ hRF
    have hTrStd : IsHomotopyTruncated k (simplicialOvercategoryFiber pStd (SSet.const d)) :=
      isHomotopyTruncated_simplicialOvercategoryFiber_sigma (fun _ : Cell m n ↦ (Δ[n] : SSet.{u}))
        pStd d fun j ↦
        isHomotopyTruncated_simplicialOvercategoryFiber_stdSimplex
          (Sigma.ι (fun _ : Cell m n ↦ (Δ[n] : SSet.{u})) j ≫ pStd)
          d (fun v ↦ hp ((Sigma.ι (fun _ : Cell m n ↦ (Δ[n] : SSet.{u})) j ≫ b m n).app (op ⦋0⦌) v))
    have hTrBdry : IsHomotopyTruncated k (simplicialOvercategoryFiber pBdry (SSet.const d)) :=
      isHomotopyTruncated_simplicialOvercategoryFiber_sigma (fun _ : Cell m n ↦ D) pBdry d fun j ↦
        hBoundary (Sigma.ι (fun _ : Cell m n ↦ D) j ≫ pBdry)
          (fun v ↦ hp (((Sigma.ι (fun _ : Cell m n ↦ D) j ≫ l m n ≫ b m n).app (op ⦋0⦌)) v))
    have hTrSk : IsHomotopyTruncated k (simplicialOvercategoryFiber pSk (SSet.const d)) :=
      ih K pSk (fun v ↦ hp ((r m n).app (op ⦋0⦌) v))
    exact isHomotopyTruncated_pullback_of_fibration hpb hTrStd hTrSk hTrBdry

/-- If the mapping spaces out of `d` to the vertices of `p` are `k`-truncated,
so is the space of cones over `p` with vertex `d`. -/
private theorem isHomotopyTruncated_simplicialOvercategoryFiber
    {K C : SSet.{u}} [C.Quasicategory] {k : ℤ} (p : K ⟶ C)
    (d : C _⦋0⦌)
    (hp : ∀ v : K _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace d (p.app (op ⦋0⦌) v))) :
    IsHomotopyTruncated k (simplicialOvercategoryFiber p (SSet.const d)) := by
  let S := SSet.relativeCellComplex K
  let cS : Cocone S.F := ⟨K, S.incl⟩
  have hPres : ∀ T : SSet.{u}, PreservesColimitsOfShape ℕ (simplicialJoinUnderLeft T) := fun T ↦ by
    have : PreservesColimitsOfShape (AsSmall.{u} ℕ) (simplicialJoinUnderLeft T) :=
      simplicialJoinUnderLeft_preservesColimitsOfShape (AsSmall.{u} ℕ) T
    let e : AsSmall.{u} ℕ ≌ ℕ := AsSmall.equiv.symm
    exact preservesColimitsOfShape_of_equiv e (simplicialJoinUnderLeft T)
  let hLim := isLimit_simplicialOvercategoryFiberCone S.F (c := cS) S.isColimit hPres p d
  have (n : ℕ) : ((simplicialOvercategoryFiberDiagram S.F cS p d).obj (op n)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ (SSet.const d)
  have hTr : ∀ n : ℕ, IsHomotopyTruncated k
      ((simplicialOvercategoryFiberDiagram S.F cS p d).obj (op n)) := fun n ↦
    isHomotopyTruncated_simplicialOvercategoryFiber_skeleton n K (cS.ι.app n ≫ p) d
      (fun v ↦ hp ((cS.ι.app n).app (op ⦋0⦌) v))
  have : (simplicialOvercategoryFiberCone S.F cS p d).pt.KanComplex :=
    kanComplex_simplicialOvercategoryFiber p (SSet.const d)
  have hFib : ∀ n : ℕ, Fibration
      ((simplicialOvercategoryFiberDiagram S.F cS p d).map (homOfLE (Nat.le_succ n)).op) := by
    intro n
    have : Mono (S.F.map (homOfLE (Nat.le_succ n))) :=
      inferInstanceAs (Mono (SSet.relativeCellComplexOfMono.r (emptyInclusion K) n))
    have hRF := isRightFibration_simplicialOvercategoryFiberRestrict
      (p := cS.ι.app (n + 1) ≫ p) (r := cS.ι.app n ≫ p)
      (S.F.map (homOfLE (Nat.le_succ n)))
      (by rw [← Category.assoc, cS.w]) (SSet.const d)
    exact fibration_of_isRightFibration_of_kanComplex _ hRF
  exact isHomotopyTruncated_of_isLimit_nat_tower hLim hFib hTr

private abbrev joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

private theorem joinAssoc_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (joinAssoc X' Y' Z').hom =
      (joinAssoc X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f g h

private theorem mapInl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator X Y Z

private theorem mapInr_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (joinAssoc X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

private theorem inr_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

private def iteratedOvercategoryProbe {K C : SSet.{u}}
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (Y : SSet.{u}) :
    (Y ⟶ simplicialOvercategory
      (SSet.const ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ pBar)).symm
        ⟨pBar, rfl⟩) : (Δ[0] : SSet.{u}) ⟶ _)) ≃
      (Y ⟶ simplicialOvercategory pBar) := by
  let p : K ⟶ C := simplicialJoinInr Δ[0] K ≫ pBar
  let c0 : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  refine (simplicialOvercategoryHomEquiv (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _) Y).trans ?_
  refine Equiv.trans ?_ (simplicialOvercategoryHomEquiv pBar Y).symm
  let e := joinAssoc Y (Δ[0] : SSet.{u}) K
  have hConst : (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) (SSet.const c0)).val = pBar := by
    have h1 : (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _) = SSet.yonedaEquiv.symm c0 := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    rw [h1, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨pBar, rfl⟩)
  refine
    { toFun := fun g ↦
        ⟨e.inv ≫ (simplicialOvercategoryHomEquiv p (simplicialJoin Y Δ[0]) g.val).val, by
          have h1 := simplicialOvercategoryHomEquiv_naturality p (simplicialJoinInr Y Δ[0]) g.val
          rw [g.property, hConst] at h1
          have h2 : simplicialJoinInr Y (simplicialJoin Δ[0] K) ≫ e.inv =
              simplicialJoinBifunctor.map (simplicialJoinInr Y Δ[0] ×ₘ 𝟙 K) := by
            rw [Iso.comp_inv_eq]
            exact (mapInr_joinAssoc Y Δ[0] K).symm
          rw [← Category.assoc, h2]
          exact h1.symm⟩
      invFun := fun h ↦
        ⟨(simplicialOvercategoryHomEquiv p (simplicialJoin Y Δ[0])).symm
          ⟨e.hom ≫ h.val, by
            rw [← Category.assoc, inr_joinAssoc, Category.assoc, h.property]⟩, by
          apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hConst,
            ← Category.assoc, mapInr_joinAssoc Y Δ[0] K, h.property]⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply (simplicialOvercategoryHomEquiv p (simplicialJoin Y Δ[0])).injective
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact Iso.hom_inv_id_assoc e _
      right_inv := fun h ↦ by
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact Iso.inv_hom_id_assoc e _ }

private theorem iteratedOvercategoryProbe_naturality {K C Y Z : SSet.{u}}
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (k : Y ⟶ Z)
    (g : Z ⟶ simplicialOvercategory
      (SSet.const ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ pBar)).symm
        ⟨pBar, rfl⟩) : (Δ[0] : SSet.{u}) ⟶ _)) :
    iteratedOvercategoryProbe pBar Y (k ≫ g) = k ≫ iteratedOvercategoryProbe pBar Z g := by
  apply (simplicialOvercategoryHomEquiv pBar Y).injective
  apply Subtype.ext
  simp only [iteratedOvercategoryProbe, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
  have hnat := joinAssoc_naturality k (𝟙 (Δ[0] : SSet.{u})) (𝟙 K)
  simp only [← prod_id, CategoryTheory.Functor.map_id] at hnat
  have hinv : (joinAssoc Y Δ[0] K).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 K) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin Δ[0] K)) ≫
        (joinAssoc Z Δ[0] K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hinv, Category.assoc]

/-- Reassociation isomorphism `(C_{/p})_{/c₀} ≅ C_{/p̄}` for a cone `p̄ : Δ[0] ⋆ K ⟶ C` with
restriction `p = inr ≫ p̄`. -/
private def iteratedOvercategoryIso {K C : SSet.{u}}
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    simplicialOvercategory
      (SSet.const ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ pBar)).symm
        ⟨pBar, rfl⟩) : (Δ[0] : SSet.{u}) ⟶ _) ≅
      simplicialOvercategory pBar where
  hom := iteratedOvercategoryProbe pBar _ (𝟙 _)
  inv := (iteratedOvercategoryProbe pBar _).symm (𝟙 _)
  hom_inv_id := by
    apply (iteratedOvercategoryProbe pBar _).injective
    rw [iteratedOvercategoryProbe_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← iteratedOvercategoryProbe_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem iteratedOvercategoryIso_hom_restrict {K C : SSet.{u}}
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    (iteratedOvercategoryIso pBar).hom ≫
        simplicialOvercategoryRestrict (simplicialJoinInr Δ[0] K) rfl =
      simplicialOvercategoryProjection
        (SSet.const ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ pBar)).symm
          ⟨pBar, rfl⟩) : (Δ[0] : SSet.{u}) ⟶ _) := by
  let p : K ⟶ C := simplicialJoinInr Δ[0] K ≫ pBar
  let c0 := (simplicialOvercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let X := simplicialOvercategory (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _)
  apply (simplicialOvercategoryHomEquiv p X).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict (simplicialJoinInr Δ[0] K) rfl]
  change simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Δ[0] K) ≫
    (simplicialOvercategoryHomEquiv pBar X (iteratedOvercategoryProbe pBar X (𝟙 X))).val =
    (simplicialOvercategoryHomEquiv p X
      (simplicialOvercategoryProjection (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _))).val
  have hProj : simplicialOvercategoryProjection (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _) =
      simplicialJoinInl X Δ[0] ≫
        (simplicialOvercategoryHomEquiv (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _) X (𝟙 X)).val :=
    simplicialOvercategoryProjection_homEquiv (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _) (𝟙 X)
  rw [hProj, simplicialOvercategoryHomEquiv_naturality]
  simp only [iteratedOvercategoryProbe, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  have hMap : simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Δ[0] K) ≫
      (joinAssoc X Δ[0] K).inv =
      simplicialJoinBifunctor.map (simplicialJoinInl X Δ[0] ×ₘ 𝟙 K) := by
    rw [Iso.comp_inv_eq]
    exact (mapInl_joinAssoc X Δ[0] K).symm
  rw [← Category.assoc, hMap]

/-- Truncation of the mapping spaces out of a fixed probe is stable under limits. -/
theorem IsLimitDiagram.isHomotopyTruncated_rightMappingSpace {K C : SSet.{u}}
    [C.Quasicategory] {k : ℤ} {d : C _⦋0⦌}
    {pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hLim : IsLimitDiagram pBar)
    (hp : ∀ v : K _⦋0⦌, IsHomotopyTruncated k
      (rightMappingSpace d ((simplicialJoinInr Δ[0] K ≫ pBar).app (op ⦋0⦌) v))) :
    IsHomotopyTruncated k (rightMappingSpace d
      (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ pBar))) := by
  let p : K ⟶ C := simplicialJoinInr Δ[0] K ≫ pBar
  let c0 := (simplicialOvercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let c : C _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ pBar)
  have hcEq : simplicialJoinInl Δ[0] K ≫ pBar = SSet.const c := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hProjTriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const c0 : (Δ[0] : SSet.{u}) ⟶ _)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection c0).1 hLim
  have hRestrTriv : trivialKanFibrations
      (simplicialOvercategoryRestrict (p := pBar) (r := p) (simplicialJoinInr Δ[0] K) rfl) := by
    have he := iteratedOvercategoryIso_hom_restrict pBar
    exact (trivialKanFibrations.arrow_mk_iso_iff
      (Arrow.isoMk (iteratedOvercategoryIso pBar) (Iso.refl _)
        (he.trans (Category.comp_id _).symm))).1 hProjTriv
  have hFibInrTriv : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := pBar) (r := p)
        (simplicialJoinInr Δ[0] K) rfl (SSet.const d)) := by
    have outer : IsPullback
        (simplicialOvercategoryFiberRestrict (simplicialJoinInr Δ[0] K) rfl (SSet.const d) ≫
          pullback.snd (simplicialOvercategoryProjection p) (SSet.const d))
        (pullback.fst (simplicialOvercategoryProjection pBar) (SSet.const d))
        (SSet.const d)
        (simplicialOvercategoryRestrict (simplicialJoinInr Δ[0] K) rfl ≫
          simplicialOvercategoryProjection p) := by
      rw [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
      exact (IsPullback.of_hasPullback (simplicialOvercategoryProjection pBar) (SSet.const d)).flip
    have pb := outer.of_right
      (simplicialOvercategoryFiberRestrict_fst (simplicialJoinInr Δ[0] K) rfl (SSet.const d))
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) (SSet.const d)).flip
    exact trivialKanFibrations.of_isPullback pb.flip hRestrTriv
  have hFibInlTriv : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := pBar) (r := simplicialJoinInl Δ[0] K ≫ pBar)
        (simplicialJoinInl Δ[0] K) rfl (SSet.const d)) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (simplicialJoinInl Δ[0] K) (leftAnodyneExtensions_simplicialJoinInl_point K) pBar (SSet.const d)
  have : (simplicialOvercategoryFiber pBar (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber pBar (SSet.const d)
  have : (simplicialOvercategoryFiber p (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber p (SSet.const d)
  have : (simplicialOvercategoryFiber (simplicialJoinInl Δ[0] K ≫ pBar) (SSet.const d)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (simplicialJoinInl Δ[0] K ≫ pBar) (SSet.const d)
  have hTrP : IsHomotopyTruncated k (simplicialOvercategoryFiber p (SSet.const d)) :=
    isHomotopyTruncated_simplicialOvercategoryFiber p d hp
  have hTrBar : IsHomotopyTruncated k (simplicialOvercategoryFiber pBar (SSet.const d)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hFibInrTriv) k).2 hTrP
  have hTrInl : IsHomotopyTruncated k
      (simplicialOvercategoryFiber (simplicialJoinInl Δ[0] K ≫ pBar) (SSet.const d)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hFibInlTriv) k).1 hTrBar
  let e : simplicialOvercategoryFiber (simplicialJoinInl Δ[0] K ≫ pBar) (SSet.const d) ≅
      rightMappingSpace d c :=
    simplicialOvercategoryFiberCongr hcEq rfl
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e.hom) k).1 hTrInl

/-- **HTT Proposition 5.5.6.5 (cone vertex).** A limit of a diagram of
`k`-truncated objects is `k`-truncated. -/
theorem IsLimitDiagram.isTruncatedObject {K C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hLim : IsLimitDiagram pBar)
    (hp : ∀ v : K _⦋0⦌, IsTruncatedObject k ((simplicialJoinInr Δ[0] K ≫ pBar).app (op ⦋0⦌) v)) :
    IsTruncatedObject k (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ pBar)) :=
  fun d ↦ hLim.isHomotopyTruncated_rightMappingSpace (fun v ↦ hp v d)

/-- **HTT Proposition 5.5.6.5 (cone range).** Under the hypotheses of `IsLimitDiagram.isTruncatedObject`,
the entire limit cone `pBar : Δ[0] ⋆ K ⟶ C` factors through the full subcategory `τ≤k C`. -/
theorem IsLimitDiagram.range_le_truncatedObjects {K C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hLim : IsLimitDiagram pBar)
    (hp : ∀ v : K _⦋0⦌, IsTruncatedObject k ((simplicialJoinInr Δ[0] K ≫ pBar).app (op ⦋0⦌) v)) :
    Subcomplex.range pBar ≤ truncatedObjects k C := by
  refine simplicialJoin_range_le_fullSubcategory (truncatedObjectProperty k C) pBar ?_ ?_
  · apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply stdSimplex.obj₀Equiv.injective
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    subst hv
    exact hLim.isTruncatedObject hp
  · apply range_le_fullSubcategory_of_vertices
    intro v
    exact hp v

/-- **HTT Proposition 5.5.6.5 (stability under limits).** A limit diagram `pBar : Δ[0] ⋆ K ⟶ τ≤k C`
whose composite with `(truncatedObjects k C).ι` is a limit diagram in `C` is already a limit diagram
in `τ≤k C`. -/
theorem IsLimitDiagram.isLimitDiagram_truncatedObjects {K C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (truncatedObjects k C : SSet.{u})}
    (hLim : IsLimitDiagram (pBar ≫ (truncatedObjects k C).ι)) :
    IsLimitDiagram pBar := by
  let i := (truncatedObjects k C).ι
  let p := simplicialJoinInr Δ[0] K ≫ pBar
  let pC := simplicialJoinInr Δ[0] K ≫ (pBar ≫ i)
  let c0 := (simplicialOvercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let c0C := (simplicialOvercategoryVertexEquiv pC).symm ⟨pBar ≫ i, rfl⟩
  let post : simplicialOvercategory p ⟶ simplicialOvercategory pC :=
    simplicialOvercategoryPostcomp p i
  have hPostC0 : post.app (op ⦋0⦌) c0 = c0C := by
    apply (simplicialOvercategoryVertexEquiv pC).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    have h1 : SSet.yonedaEquiv.symm (post.app (op ⦋0⦌) c0) = SSet.yonedaEquiv.symm c0 ≫ post :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [h1]
    change (simplicialOvercategoryHomEquiv pC Δ[0]
      (SSet.yonedaEquiv.symm c0 ≫ simplicialOvercategoryChange p (𝟙 K) i rfl)).val =
      (simplicialOvercategoryVertexEquiv pC c0C).val
    rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val]
    have hL : (simplicialOvercategoryVertexEquiv p c0).val = pBar :=
      congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨pBar, rfl⟩)
    have hR : (simplicialOvercategoryVertexEquiv pC c0C).val = pBar ≫ i :=
      congrArg Subtype.val ((simplicialOvercategoryVertexEquiv pC).apply_symm_apply ⟨pBar ≫ i, rfl⟩)
    rw [hL, hR]
  intro m a ha
  obtain ⟨gC, hgC⟩ := hLim m (a ≫ post) (by
    change post.app (op ⦋0⦌) (a.app (op ⦋0⦌) (boundaryLastVertex m)) = c0C
    rw [ha, hPostC0])
  let hC := simplicialOvercategoryHomEquiv pC Δ[m + 1] gC
  have hRange : Subcomplex.range hC.val ≤ truncatedObjects k C := by
    refine simplicialJoin_range_le_fullSubcategory (truncatedObjectProperty k C) hC.val ?_ ?_
    · apply range_le_fullSubcategory_of_vertices
      intro u
      obtain ⟨j, hj⟩ := exists_ne (stdSimplex.obj₀Equiv u)
      have huMem : u ∈ (boundary (m + 1)).obj (op ⦋0⦌) := by
        apply (mem_boundary_iff_notMem_range u).2
        refine ⟨j, ?_⟩
        rintro ⟨t, ht⟩
        have ht0 : t = 0 := Fin.eq_zero t
        subst ht0
        exact hj ht.symm
      let uB : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := ⟨u, huMem⟩
      have hRestr := simplicialOvercategoryHomEquiv_naturality pC (boundary (m + 1)).ι gC
      rw [hgC] at hRestr
      have hPostA : (simplicialOvercategoryHomEquiv pC (∂Δ[m + 1]) (a ≫ post)).val =
          (simplicialOvercategoryHomEquiv p (∂Δ[m + 1]) a).val ≫ i := by
        change (simplicialOvercategoryHomEquiv pC (∂Δ[m + 1])
          (a ≫ simplicialOvercategoryChange p (𝟙 K) i rfl)).val = _
        rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
      rw [hPostA] at hRestr
      have hInlNat := simplicialJoinInl_naturality (boundary (m + 1)).ι (𝟙 K)
      have hEq : (simplicialJoinInl Δ[m + 1] K ≫ hC.val).app (op ⦋0⦌) u =
          i.app (op ⦋0⦌) ((simplicialOvercategoryHomEquiv p (∂Δ[m + 1]) a).val.app (op ⦋0⦌)
            ((simplicialJoinInl (∂Δ[m + 1]) K).app (op ⦋0⦌) uB)) := by
        have hcomp := congrArg (simplicialJoinInl (∂Δ[m + 1]) K ≫ ·) hRestr
        have hR : simplicialJoinInl (∂Δ[m + 1]) K ≫
            simplicialJoinBifunctor.map ((boundary (m + 1)).ι ×ₘ 𝟙 K) ≫ hC.val =
            (boundary (m + 1)).ι ≫ simplicialJoinInl Δ[m + 1] K ≫ hC.val := by
          rw [← Category.assoc, hInlNat, Category.assoc]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hcomp.trans hR) (op ⦋0⦌)) uB).symm
      rw [hEq]
      exact (mem_fullSubcategory_obj_zero (truncatedObjectProperty k C) _).1
        ((simplicialOvercategoryHomEquiv p (∂Δ[m + 1]) a).val.app (op ⦋0⦌)
          ((simplicialJoinInl (∂Δ[m + 1]) K).app (op ⦋0⦌) uB)).prop
    · rw [hC.property]
      rintro d _ ⟨s, rfl⟩
      exact (p.app d s).prop
  let hSub : simplicialJoin (Δ[m + 1] : SSet.{u}) K ⟶ (truncatedObjects k C : SSet.{u}) :=
    Subcomplex.lift hC.val hRange
  have hSub_inr : simplicialJoinInr (Δ[m + 1] : SSet.{u}) K ≫ hSub = p := by
    apply (cancel_mono i).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact hC.property
  let g : (Δ[m + 1] : SSet.{u}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p Δ[m + 1]).symm ⟨hSub, hSub_inr⟩
  refine ⟨g, ?_⟩
  apply (simplicialOvercategoryHomEquiv p (∂Δ[m + 1])).injective
  apply Subtype.ext
  apply (cancel_mono i).1
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc,
    Subcomplex.lift_ι]
  have hRestr := simplicialOvercategoryHomEquiv_naturality pC (boundary (m + 1)).ι gC
  rw [hgC] at hRestr
  have hPostA : (simplicialOvercategoryHomEquiv pC (∂Δ[m + 1]) (a ≫ post)).val =
      (simplicialOvercategoryHomEquiv p (∂Δ[m + 1]) a).val ≫ i := by
    change (simplicialOvercategoryHomEquiv pC (∂Δ[m + 1])
      (a ≫ simplicialOvercategoryChange p (𝟙 K) i rfl)).val = _
    rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact hRestr.symm.trans hPostA

/-! ### Section 6: Remarks 5.5.6.6 & 5.5.6.7 (coCartesian fibrations & correspondences) -/

private def opPointIso : (Δ[0] : SSet.{u}).op ≅ (Δ[0] : SSet.{u}) :=
  letI : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  (stdSimplex.isTerminalObj₀.isTerminalObj SSet.opFunctor.{u}).uniqueUpToIso
    stdSimplex.isTerminalObj₀

private theorem opFunctor_map_const {D : SSet.{u}} (d : D _⦋0⦌) :
    opPointIso.inv ≫ SSet.opFunctor.map (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) =
      SSet.const (SSet.opObjEquiv.symm d) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  have hv : opPointIso.inv.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.opObjEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  change (SSet.opFunctor.map (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌)
    (opPointIso.inv.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
  rw [hv]
  change SSet.opObjEquiv.symm ((SSet.const d : (Δ[0] : SSet.{u}) ⟶ D).app (op ⦋0⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
  rw [const_app_zero]

/-- The opposite of the strict fiber `C ×_D {d}` is isomorphic to the strict fiber of `pᵒᵖ`
over `dᵒᵖ`. -/
private def opStrictFiberIso {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) :
    (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).op ≅
      pullback (SSet.opFunctor.map p) (SSet.const (SSet.opObjEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ D.op) := by
  letI : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hpb1 : IsPullback
      (SSet.opFunctor.map (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)))
      (SSet.opFunctor.map (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)))
      (SSet.opFunctor.map p)
      (SSet.opFunctor.map (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) :=
    (IsPullback.of_hasPullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).map SSet.opFunctor
  have hpb2 : IsPullback
      (SSet.opFunctor.map (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)))
      (SSet.opFunctor.map (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) ≫ opPointIso.hom)
      (SSet.opFunctor.map p)
      (SSet.const (SSet.opObjEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ D.op) :=
    hpb1.of_iso (Iso.refl _) (Iso.refl _) opPointIso (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, opFunctor_map_const])
  exact hpb2.isoPullback

private theorem opStrictFiberIso_hom_fst {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) :
    (opStrictFiberIso p d).hom ≫
        pullback.fst (SSet.opFunctor.map p) (SSet.const (SSet.opObjEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ D.op) =
      SSet.opFunctor.map (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) :=
  IsPullback.isoPullback_hom_fst _

private theorem opStrictFiberIso_hom_strictFiberVertex {C D : SSet.{u}} (p : C ⟶ D)
    {d : D _⦋0⦌} (c : C _⦋0⦌) (hc : p.app (op ⦋0⦌) c = d) :
    (opStrictFiberIso p d).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (strictFiberVertex p c hc)) =
      strictFiberVertex (SSet.opFunctor.map p) (SSet.opObjEquiv.symm c)
        (by
          change SSet.opObjEquiv.symm (p.app (op ⦋0⦌) c) = SSet.opObjEquiv.symm d
          rw [hc]) := by
  let q := SSet.opFunctor.map p
  let d' : D.op _⦋0⦌ := SSet.opObjEquiv.symm d
  let c' : C.op _⦋0⦌ := SSet.opObjEquiv.symm c
  have hc' : q.app (op ⦋0⦌) c' = d' := by
    change SSet.opObjEquiv.symm (p.app (op ⦋0⦌) c) = SSet.opObjEquiv.symm d
    rw [hc]
  let lhsV := (opStrictFiberIso p d).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (strictFiberVertex p c hc))
  let rhsV := strictFiberVertex q c' hc'
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    have hL : SSet.yonedaEquiv (SSet.yonedaEquiv.symm lhsV ≫ pullback.fst q (SSet.const d')) =
        (pullback.fst q (SSet.const d')).app (op ⦋0⦌) lhsV := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hR : SSet.yonedaEquiv (SSet.yonedaEquiv.symm rhsV ≫ pullback.fst q (SSet.const d')) = c' := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, strictFiberVertex_fst]
    refine hL.trans (Eq.trans ?_ hR.symm)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (opStrictFiberIso_hom_fst p d) (op ⦋0⦌))
      (SSet.opObjEquiv.symm (strictFiberVertex p c hc))
    refine h1.trans ?_
    change SSet.opObjEquiv.symm ((pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app
      (op ⦋0⦌) (strictFiberVertex p c hc)) = c'
    rw [strictFiberVertex_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem app_zero_of_δ_one_comp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) {v : X _⦋0⦌}
    (h : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const v) :
    e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
  have h1 := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
  have h0 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.ext; intro i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
  rwa [h0] at h1

private theorem app_one_of_δ_zero_comp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) {v : X _⦋0⦌}
    (h : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const v) :
    e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v := by
  have h1 := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
  have h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
    apply stdSimplex.ext; intro i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
  rwa [h0] at h1

private theorem isIso_rightMappingSpaceMap_of_iso {A B : SSet.{u}} (e : A ≅ B)
    (u₁ u₂ : A _⦋0⦌) :
    IsIso (rightMappingSpaceMap e.hom u₁ u₂) := by
  let w₁ := e.hom.app (op ⦋0⦌) u₁
  let w₂ := e.hom.app (op ⦋0⦌) u₂
  have hw₁ : e.inv.app (op ⦋0⦌) w₁ = u₁ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) u₁
  have hw₂ : e.inv.app (op ⦋0⦌) w₂ = u₂ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) u₂
  let eR : rightMappingSpace u₁ u₂ ≅ rightMappingSpace w₁ w₂ :=
    { hom := rightMappingSpaceMap e.hom u₁ u₂
      inv := rightMappingSpaceMap e.inv w₁ w₂ ≫
        (simplicialOvercategoryFiberCongr (by rw [hw₂]) (by rw [hw₁])).hom
      hom_inv_id := by
        apply simplicialOvercategoryFiber_hom_ext
        rw [← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
          ← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv,
          ← Category.id_comp (rightMappingSpaceMap e.hom u₁ u₂), rightMappingSpaceMap_homEquiv,
          Category.assoc, e.hom_inv_id, Category.comp_id, rightMappingSpaceHomEquiv_val]
      inv_hom_id := by
        apply simplicialOvercategoryFiber_hom_ext
        rw [← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv,
          rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_congr_hom,
          ← rightMappingSpaceHomEquiv_val, ← Category.id_comp (rightMappingSpaceMap e.inv w₁ w₂),
          rightMappingSpaceMap_homEquiv, Category.assoc, e.inv_hom_id, Category.comp_id,
          rightMappingSpaceHomEquiv_val] }
  exact Iso.isIso_hom eR

/-- **HTT Remark 5.5.6.6.** Let `p : C ⟶ D` be a coCartesian fibration of ∞-categories and `c` an
object of `C`. If `c` is `k`-truncated in the strict fiber `C_{p(c)}` and `p(c)` is `k`-truncated
in `D`, then `c` is `k`-truncated in `C`. -/
theorem IsCocartesianFibration.isTruncatedObject_of_fiber_and_base
    {C D : SSet.{u}} [D.Quasicategory] {p : C ⟶ D} (hp : IsCocartesianFibration p)
    {k : ℤ} (c : C _⦋0⦌)
    (hc_fiber : IsTruncatedObject k (strictFiberVertex p c rfl))
    (hc_base : IsTruncatedObject k (p.app (op ⦋0⦌) c)) :
    IsTruncatedObject k c := by
  let q : C.op ⟶ D.op := SSet.opFunctor.map p
  have hqCart : IsCartesianFibration q := hp
  have : InnerFibration q := hqCart.innerFibration
  have : InnerFibration p :=
    (SSet.innerFibration_iff p).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).2
        ((SSet.innerFibration_iff q).1 inferInstance))
  have : C.Quasicategory := SSet.quasicategory_of_innerFibration p
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  let d : D _⦋0⦌ := p.app (op ⦋0⦌) c
  have : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  have : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).op.Quasicategory := quasicategory_op
  have : (pullback q (SSet.const (SSet.opObjEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ D.op)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd q _)
  intro c'
  rw [← isHomotopyTruncated_rightMappingSpace_op_iff c' c k]
  let x : C.op _⦋0⦌ := SSet.opObjEquiv.symm c
  let y : C.op _⦋0⦌ := SSet.opObjEquiv.symm c'
  let f : rightMappingSpace x y ⟶ rightMappingSpace (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) :=
    rightMappingSpaceMap q x y
  have : Fibration f := fibration_rightMappingSpaceMap q x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have : (rightMappingSpace (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hBaseTr : IsHomotopyTruncated k (rightMappingSpace (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)) := by
    change IsHomotopyTruncated k
      (rightMappingSpace (SSet.opObjEquiv.symm (p.app (op ⦋0⦌) c))
        (SSet.opObjEquiv.symm (p.app (op ⦋0⦌) c')))
    rw [isHomotopyTruncated_rightMappingSpace_op_iff]
    exact hc_base (p.app (op ⦋0⦌) c')
  refine isHomotopyTruncated_of_fibration_of_truncated_vertexFibers f hBaseTr fun v ↦ ?_
  -- Lift the edge in `D.op` classified by `v` to a `q`-Cartesian edge ending at `y`.
  let a := localRightMappingSpaceStdSimplexEquiv (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) 0 v
  have ha0 : a.val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) x := by
    have hinl : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [augmentedInl'_eval]; rfl
    exact app_zero_of_δ_one_comp a.val
      ((congrArg (fun m ↦ stdSimplex.map m ≫ a.val) hinl.symm).trans a.property.1)
  have ha1 : a.val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = q.app (op ⦋0⦌) y := by
    have hinr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [augmentedInr'_eval]; rfl
    exact app_one_of_δ_zero_comp a.val
      ((congrArg (fun m ↦ stdSimplex.map m ≫ a.val) hinr.symm).trans a.property.2)
  have hTarget : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C.op) ≫ q =
      stdSimplex.δ (0 : Fin 2) ≫ a.val := by
    rw [SSet.const_comp, stdSimplex_δ_zero_comp_eq_const a.val ha1]
  obtain ⟨e, he_target, he_proj, he_cart⟩ := hqCart.2 a.val (SSet.const y) hTarget
  have hx_e : (e ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) x := by
    rw [he_proj]; exact ha0
  have hy_e : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y :=
    app_one_of_δ_zero_comp e he_target
  have hv_eq : (SSet.const (cartesianFiberSequenceBaseVertex q e hx_e hy_e) :
      (Δ[0] : SSet.{u}) ⟶ rightMappingSpace (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)) = v := by
    apply (rightMappingSpaceHomEquiv Δ[0] (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)).injective
    apply Subtype.ext
    rw [rightMappingSpaceHomEquiv_const_edgeVertex, he_proj]
    change (simplicialJoinStdIso.{u} 0 0).hom ≫
      ((simplicialJoinStdIso.{u} 0 0).inv ≫
        (rightMappingSpaceHomEquiv Δ[0] (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) v).val ≫ 𝟙 _) = _
    simp only [Category.comp_id, Iso.hom_inv_id_assoc]
  rw [← hv_eq]
  obtain ⟨g, hg⟩ := exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge q e hx_e hy_e
    he_cart.isLocallyCartesianEdge
  have : (rightMappingSpaceMapFiber q x y (cartesianFiberSequenceBaseVertex q e hx_e hy_e)).KanComplex :=
    kanComplex_rightMappingSpaceMapFiber q x y _
  have : (cartesianFiberSequenceFiber q e hx_e).KanComplex :=
    kanComplex_cartesianFiberSequenceFiber q e hx_e
  rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hg k]
  -- Transfer truncation of `cartesianFiberSequenceFiber q e hx_e` across `opStrictFiberIso p d`.
  let iso := opStrictFiberIso p d
  let u1 : pullback (SSet.opFunctor.map p) (SSet.const (SSet.opObjEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ D.op) _⦋0⦌ :=
    strictFiberVertex q x rfl
  let u2 : pullback (SSet.opFunctor.map p) (SSet.const (SSet.opObjEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ D.op) _⦋0⦌ :=
    strictFiberVertex q (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hx_e
  let w1 := iso.inv.app (op ⦋0⦌) u1
  let w2 := iso.inv.app (op ⦋0⦌) u2
  have hw1 : w1 = SSet.opObjEquiv.symm (strictFiberVertex p c rfl) := by
    have h := opStrictFiberIso_hom_strictFiberVertex p c rfl
    have h' := congrArg (iso.inv.app (op ⦋0⦌)) h.symm
    have hinv : iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (strictFiberVertex p c rfl))) =
        SSet.opObjEquiv.symm (strictFiberVertex p c rfl) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _
    exact h'.trans hinv
  have hMapIso : IsIso (rightMappingSpaceMap iso.inv u1 u2) :=
    isIso_rightMappingSpaceMap_of_iso iso.symm u1 u2
  have : (rightMappingSpace u1 u2).KanComplex := rightMappingSpace_kanComplex u1 u2
  have : (rightMappingSpace w1 w2).KanComplex := rightMappingSpace_kanComplex w1 w2
  change IsHomotopyTruncated k (rightMappingSpace u1 u2)
  rw [isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceMap iso.inv u1 u2)) k]
  change IsHomotopyTruncated k (rightMappingSpace w1 w2)
  rw [hw1]
  have hw2 : w2 = SSet.opObjEquiv.symm (SSet.opObjEquiv w2) := (SSet.opObjEquiv.symm_apply_apply w2).symm
  rw [hw2, isHomotopyTruncated_rightMappingSpace_op_iff]
  exact hc_fiber (SSet.opObjEquiv w2)

/-- The terminal vertex `1` of `Δ[1]` is `k`-truncated for every `k : ℤ`. -/
private theorem isTruncatedObject_stdSimplex_one_last (k : ℤ) :
    IsTruncatedObject k (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) := by
  intro u
  have hle : stdSimplex.obj₀Equiv u ≤ (1 : Fin 2) := Fin.le_last _
  have hT : IsTerminal (rightMappingSpace (C := (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv u))
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :=
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex hle).ofIso
      (rightMappingSpaceIso _ _).symm
  rw [Equiv.symm_apply_apply] at hT
  exact isHomotopyTruncated_of_isTerminal hT k

/-- **HTT Remark 5.5.6.7 (target fiber into total space).** Let `p : M ⟶ Δ[1]` be a coCartesian
fibration (a correspondence from `M₀ = p⁻¹{0}` to `M₁ = p⁻¹{1}`). If `d ∈ M₁` is `k`-truncated in
`M₁`, then `d` is `k`-truncated in `M`. -/
theorem IsCocartesianFibration.isTruncatedObject_of_correspondence_target
    {M : SSet.{u}} {p : M ⟶ (Δ[1] : SSet.{u})} (hp : IsCocartesianFibration p)
    {k : ℤ} {d : M _⦋0⦌} (hd : p.app (op ⦋0⦌) d = stdSimplex.obj₀Equiv.symm 1)
    (hd_fiber : IsTruncatedObject k (strictFiberVertex p d hd)) :
    IsTruncatedObject k d := by
  have hd_fiber' : IsTruncatedObject k (strictFiberVertex p d rfl) := by
    have hGen : ∀ (b : (Δ[1] : SSet.{u}) _⦋0⦌) (hb : p.app (op ⦋0⦌) d = b),
        IsTruncatedObject k (strictFiberVertex p d hb) →
        IsTruncatedObject k (strictFiberVertex p d rfl) := by
      rintro b rfl h; exact h
    exact hGen _ hd hd_fiber
  have hBase : IsTruncatedObject k (p.app (op ⦋0⦌) d) := by
    rw [hd]; exact isTruncatedObject_stdSimplex_one_last k
  exact hp.isTruncatedObject_of_fiber_and_base d hd_fiber' hBase

/-- **HTT Remark 5.5.6.7 (Cartesian lift in the source fiber).** Let `p : M ⟶ Δ[1]` be a
coCartesian fibration and `f : c ⟶ d` a `p`-Cartesian edge with `p(c) = 0` and `p(d) = 1`.
If `d` is `k`-truncated in `M₁ = p⁻¹{1}`, then `c` is `k`-truncated in `M₀ = p⁻¹{0}` (for every
`k : ℤ`). -/
theorem IsCocartesianFibration.isTruncatedObject_in_sourceFiber_of_cartesianEdge
    {M : SSet.{u}} {p : M ⟶ (Δ[1] : SSet.{u})} (hp : IsCocartesianFibration p)
    {k : ℤ} {f : (Δ[1] : SSet.{u}) ⟶ M} (hf : IsCartesianEdge p f)
    (h0 : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0)
    (h1 : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1)
    (hd_fiber : IsTruncatedObject k
      (strictFiberVertex p (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h1)) :
    IsTruncatedObject k
      (strictFiberVertex p (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0) := by
  have : InnerFibration (SSet.opFunctor.map p) := hp.innerFibration
  have : InnerFibration p :=
    (SSet.innerFibration_iff p).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).2
        ((SSet.innerFibration_iff _).1 inferInstance))
  have : M.Quasicategory := SSet.quasicategory_of_innerFibration p
  let d : M _⦋0⦌ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hd_M : IsTruncatedObject k d :=
    hp.isTruncatedObject_of_correspondence_target h1 hd_fiber
  intro xFib
  let x : M _⦋0⦌ := (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
    (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (op ⦋0⦌) xFib
  have hx0 : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := p)
        (g := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) (op ⦋0⦌)) xFib
    exact hcond.trans (const_app_zero _ _)
  have hx_f : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x :=
    h0.trans hx0.symm
  have hxFib_eq : strictFiberVertex p x hx0 = xFib := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, strictFiberVertex_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Relate `M₀` (over `0`) with `M_{p(x)}` (via `hx0`).
  suffices hGoal : IsHomotopyTruncated k (cartesianFiberSequenceFiber p f hx_f) by
    let p0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    have hSubst : ∀ (b : (Δ[1] : SSet.{u}) _⦋0⦌) (hb : p.app (op ⦋0⦌) x = b)
        (hf0 : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b)
        (hfx : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x),
        IsHomotopyTruncated k (cartesianFiberSequenceFiber p f hfx) →
        IsHomotopyTruncated k (rightMappingSpace (strictFiberVertex p x hb)
          (strictFiberVertex p (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hf0)) := by
      rintro b rfl hf0 hfx h
      exact h
    rw [← hxFib_eq]
    exact hSubst _ hx0 h0 hx_f hGoal
  obtain ⟨g, hg⟩ := exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge p f hx_f rfl
    hf.isLocallyCartesianEdge
  have : (rightMappingSpaceMapFiber p x d (cartesianFiberSequenceBaseVertex p f hx_f rfl)).KanComplex :=
    kanComplex_rightMappingSpaceMapFiber p x d _
  have : (cartesianFiberSequenceFiber p f hx_f).KanComplex :=
    kanComplex_cartesianFiberSequenceFiber p f hx_f
  rw [← isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hg k]
  have hIsoConst : IsIso (SSet.const (cartesianFiberSequenceBaseVertex p f hx_f rfl) :
      (Δ[0] : SSet.{u}) ⟶ rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) d)) :=
    isIso_const_rightMappingSpace_stdSimplex_one hx0 h1 _
  have hIsoFst : IsIso (pullback.fst (rightMappingSpaceMap p x d)
      (SSet.const (cartesianFiberSequenceBaseVertex p f hx_f rfl) : (Δ[0] : SSet.{u}) ⟶ _)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have : (rightMappingSpace x d).KanComplex := rightMappingSpace_kanComplex x d
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (pullback.fst (rightMappingSpaceMap p x d)
      (SSet.const (cartesianFiberSequenceBaseVertex p f hx_f rfl) : (Δ[0] : SSet.{u}) ⟶ _))) k).2
    (hd_M x)

/-- **HTT Remark 5.5.6.7 (Cartesian lift in the total space, `k ≥ -1`).** Under the hypotheses of
`isTruncatedObject_in_sourceFiber_of_cartesianEdge`, if additionally `-1 ≤ k`, then `c` is also
`k`-truncated as an object of the total space `M`. (At `k = -2`, `Hom^R_M(d, c)` is empty because
there is no morphism `1 → 0` in `Δ[1]`, so `c` is not `(-2)`-truncated in `M`.) -/
theorem IsCocartesianFibration.isTruncatedObject_in_total_of_cartesianEdge
    {M : SSet.{u}} {p : M ⟶ (Δ[1] : SSet.{u})} (hp : IsCocartesianFibration p)
    {k : ℤ} (hk : -1 ≤ k) {f : (Δ[1] : SSet.{u}) ⟶ M} (hf : IsCartesianEdge p f)
    (h0 : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0)
    (h1 : (f ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1)
    (hd_fiber : IsTruncatedObject k
      (strictFiberVertex p (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h1)) :
    IsTruncatedObject k (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  have : InnerFibration (SSet.opFunctor.map p) := hp.innerFibration
  have : InnerFibration p :=
    (SSet.innerFibration_iff p).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).2
        ((SSet.innerFibration_iff _).1 inferInstance))
  have : M.Quasicategory := SSet.quasicategory_of_innerFibration p
  let c : M _⦋0⦌ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hc_fib : IsTruncatedObject k (strictFiberVertex p c h0) :=
    hp.isTruncatedObject_in_sourceFiber_of_cartesianEdge hf h0 h1 hd_fiber
  intro x
  have : (rightMappingSpace x c).KanComplex := rightMappingSpace_kanComplex x c
  -- Split on whether `p(x)` is `0` or `1` in `Δ[1]`.
  rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)) with hxFin | ⟨j, hxFin⟩
  · have hx0 : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact hxFin
    -- Both `x` and `c` lie in `M₀`, and `Hom^R_{M₀}(x, c) ⟶ Hom^R_M(x, c)` is an isomorphism.
    let p0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let M0 := pullback p p0
    have : M0.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p p0)
    let x0 : M0 _⦋0⦌ := strictFiberVertex p x hx0
    let c0 : M0 _⦋0⦌ := strictFiberVertex p c h0
    let i0 : M0 ⟶ M := pullback.fst p p0
    have hMapIso : IsIso (rightMappingSpaceMap i0 x0 c0) := by
      apply (NatTrans.isIso_iff_isIso_app _).2
      rintro ⟨⟨n⟩⟩
      apply (isIso_iff_bijective _).2
      constructor
      · intro s₁ s₂ hs
        apply SSet.yonedaEquiv.symm.injective
        apply (rightMappingSpaceHomEquiv Δ[n] x0 c0).injective
        apply Subtype.ext
        apply pullback.hom_ext
        · have h1 := rightMappingSpaceMap_homEquiv i0 x0 c0 (SSet.yonedaEquiv.symm s₁)
          have h2 := rightMappingSpaceMap_homEquiv i0 x0 c0 (SSet.yonedaEquiv.symm s₂)
          rw [SSet.yonedaEquiv_symm_comp, hs, ← SSet.yonedaEquiv_symm_comp] at h1
          exact h1.symm.trans h2
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · intro s
        let a := rightMappingSpaceHomEquiv Δ[n] (i0.app (op ⦋0⦌) x0) (i0.app (op ⦋0⦌) c0)
          (SSet.yonedaEquiv.symm s)
        have hap : a.val ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ p0 := by
          have ha_std : (simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p =
              (simplicialJoinStdIso.{u} n 0).inv ≫ stdSimplex.isTerminalObj₀.from _ ≫ p0 := by
            apply SSet.yonedaEquiv.injective
            apply stdSimplex.ext
            intro j
            have h1 : (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p)) j ≤
                (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p)) (Fin.last (n + 1)) :=
              (stdSimplex.asOrderHom
                (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p))).monotone
                (Fin.le_last j)
            have hlast : (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p))
                (Fin.last (n + 1)) = 0 := by
              have hcomp := congrArg SSet.yonedaEquiv
                (show stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫
                    ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p) = p0 by
                  rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
                    ← Category.assoc, a.property.2, SSet.const_comp]
                  have hc0 : p.app (op ⦋0⦌) (i0.app (op ⦋0⦌) c0) = stdSimplex.obj₀Equiv.symm 0 := by
                    rw [strictFiberVertex_fst]; exact h0
                  rw [hc0])
              rw [yonedaEquiv_stdSimplex_map_comp] at hcomp
              have h0' := congrArg (fun u : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ u 0) hcomp
              change (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p))
                ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom 0) =
                stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.{u}.symm 0) at h0'
              rw [augmentedInr'_eval, Equiv.apply_symm_apply] at h0'
              exact h0'
            rw [hlast] at h1
            have hj0 : (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫ a.val ≫ p)) j = 0 :=
              le_antisymm h1 (Fin.zero_le _)
            have hrhs : (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} n 0).inv ≫
                stdSimplex.isTerminalObj₀.from _ ≫ p0)) j = 0 := by
              have hc : (simplicialJoinStdIso.{u} n 0).inv ≫
                  stdSimplex.isTerminalObj₀.from _ ≫ p0 = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
                rw [← Category.assoc, SSet.comp_const]
              rw [hc]
              exact stdSimplex.obj₀Equiv.{u}.apply_symm_apply 0
            exact hj0.trans hrhs.symm
          exact (cancel_epi (simplicialJoinStdIso.{u} n 0).inv).1 ha_std
        let liftVal : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ M0 :=
          pullback.lift a.val (stdSimplex.isTerminalObj₀.from _) hap
        have hl1 : simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ liftVal =
            stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.const x0 := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.assoc, SSet.const_comp]
            exact a.property.1
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        have hl2 : simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ liftVal = SSet.const c0 := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, SSet.const_comp]
            exact a.property.2
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        let t := SSet.yonedaEquiv ((rightMappingSpaceHomEquiv Δ[n] x0 c0).symm ⟨liftVal, hl1, hl2⟩)
        refine ⟨t, ?_⟩
        apply SSet.yonedaEquiv.symm.injective
        apply (rightMappingSpaceHomEquiv Δ[n] (i0.app (op ⦋0⦌) x0) (i0.app (op ⦋0⦌) c0)).injective
        apply Subtype.ext
        rw [← SSet.yonedaEquiv_symm_comp, rightMappingSpaceMap_homEquiv]
        simp only [t, Equiv.symm_apply_apply, Equiv.apply_symm_apply, liftVal]
        exact pullback.lift_fst _ _ _
    have hxEq : i0.app (op ⦋0⦌) x0 = x := strictFiberVertex_fst p x hx0
    have hcEq : i0.app (op ⦋0⦌) c0 = c := strictFiberVertex_fst p c h0
    let eCongr : rightMappingSpace (i0.app (op ⦋0⦌) x0) (i0.app (op ⦋0⦌) c0) ≅
        rightMappingSpace x c :=
      simplicialOvercategoryFiberCongr (by rw [hcEq]) (by rw [hxEq])
    have : (rightMappingSpace x0 c0).KanComplex := rightMappingSpace_kanComplex x0 c0
    have : (rightMappingSpace (i0.app (op ⦋0⦌) x0) (i0.app (op ⦋0⦌) c0)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have hTr1 : IsHomotopyTruncated k (rightMappingSpace (i0.app (op ⦋0⦌) x0) (i0.app (op ⦋0⦌) c0)) :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceMap i0 x0 c0)) k).1
        (hc_fib x0)
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso eCongr.hom) k).1 hTr1
  · -- Case `p(x) = 1`: there is no morphism `1 → 0` in `Δ[1]`, so `Hom^R_M(x, c)` is empty.
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have hx1 : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact hxFin
    have hEmpty : IsEmpty ((rightMappingSpace x c) _⦋0⦌) := ⟨fun s ↦ by
      let b := localRightMappingSpaceStdSimplexEquiv (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) c) 0
        (SSet.yonedaEquiv.symm ((rightMappingSpaceMap p x c).app (op ⦋0⦌) s))
      have hle : (SSet.yonedaEquiv b.val) (0 : Fin 2) ≤ (SSet.yonedaEquiv b.val) (1 : Fin 2) :=
        (stdSimplex.asOrderHom (SSet.yonedaEquiv b.val)).monotone (by decide : (0 : Fin 2) ≤ 1)
      have hb0 : (SSet.yonedaEquiv b.val) (0 : Fin 2) = 1 := by
        have hcomp := congrArg SSet.yonedaEquiv b.property.1
        rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_const] at hcomp
        have h' := congrArg (fun u : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ u 0) (hcomp.trans hx1)
        change (SSet.yonedaEquiv b.val) ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0) =
          stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.{u}.symm 1) at h'
        rw [augmentedInl'_eval, Equiv.apply_symm_apply] at h'
        exact h'
      have hb1 : (SSet.yonedaEquiv b.val) (1 : Fin 2) = 0 := by
        have hc0 : p.app (op ⦋0⦌) c = stdSimplex.obj₀Equiv.symm 0 := h0
        have hcomp := congrArg SSet.yonedaEquiv b.property.2
        rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_const] at hcomp
        have h' := congrArg (fun u : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ u 0) (hcomp.trans hc0)
        change (SSet.yonedaEquiv b.val) ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0) =
          stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.{u}.symm 0) at h'
        rw [augmentedInr'_eval, Equiv.apply_symm_apply] at h'
        exact h'
      rw [hb0, hb1] at hle
      exact absurd hle (by decide)⟩
    exact isHomotopyTruncated_of_isEmpty hk

end

end HigherToposTheory

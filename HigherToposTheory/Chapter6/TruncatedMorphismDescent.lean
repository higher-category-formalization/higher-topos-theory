module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all LeanFormalizations.Quasicategories.CofinalComposition
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter4.SectionSpaceGluing
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.UndercategoryVertexChange
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter4.DiagramDecomposition
import all HigherToposTheory.Chapter4.DiagramDecompositionExtension
import all HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import all HigherToposTheory.Chapter4.FullKappaSmallColimits
import all HigherToposTheory.Chapter4.NatSpineCofinality
import all HigherToposTheory.Chapter4.CoequalizerColimitDecomposition
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import all HigherToposTheory.Chapter4.PushoutPasting

/-!
# Descent for `(n - 2)`-truncated morphisms (HTT Theorem 6.4.4.5)

Formalization of [HTT Notation 6.4.4.2 and Theorem 6.4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669)
(April 9, 2017, printed pp. 650–651, PDF pp. 668–669).

Let `X` be a quasicategory admitting pullbacks and `w`-small colimits in which `w`-small colimits
are universal (`HasSmallUniversalColimits.{u, w} X`) and coproducts are disjoint
(`HasDisjointCoproducts X`). For any truncation degree `k : ℤ` with `-2 ≤ k` (specializing at
`k = (n : ℤ) - 2` for `n : ℕ`), this module establishes the unconditional equivalence of:

- **(1) `HasTruncatedPushoutDescent k X`**: for every pushout square in `Fun(Δ¹, X)` whose span
  vertices are `k`-truncated and whose north and west edges are Cartesian transformations, the
  south and east edges are Cartesian transformations (and the apex is automatically `k`-truncated).
- **(2) `IsLocalArrowClass.{u, w} (truncatedMorphismClass k X)`**: the class of `k`-truncated
  morphisms in `X` is local (pullback-stable, closed under `w`-small coproducts by HTT Lemma
  6.4.4.4, and satisfying pushout descent, HTT Definition 6.1.3.8 / Lemma 6.1.3.7(3)).
- **(4) `RightFibrationClassifierPreservesSmallLimits.{u, w} k X`**: the right fibration
  `𝒪_X^{(k)} → X` (`truncatedArrowPullbackTarget k X`) is classified by a functor
  `Xᵒᵖ → 𝒮` (`truncatedRightFibrationClassifier k X`, via HTT Corollary 3.3.2.8) that preserves
  all `w`-small limits (equivalently, some classifying functor preserves all `w`-small limits).
- **(5) `HasSmallTruncatedDescent.{u, w} k X`** (and its `↔` variant
  **`HasSmallTruncatedDescentIff.{u, w} k X`**): for every `w`-small simplicial set `K` and natural
  transformation `α : p → q` of colimit diagrams `p, q : K▷ → X` such that `α|_K` is Cartesian and
  each `α(x)` (`x ∈ K`) is `k`-truncated, `α` is Cartesian and `α(∞)` is `k`-truncated.

Condition **(3)** (limit preservation for a functor `Xᵒᵖ → Cat_∞` classifying the Cartesian
fibration `𝒪_X^k → X`) awaits upstream formalization of HTT Proposition 3.3.3.1.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod Cardinal CartesianMonoidalCategory

universe u w

namespace HigherToposTheory.TruncatedMorphismDescent

open TruncatedCoproductMorphisms DisjointCoproductPullback MonomorphismCriteria

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Notation 6.4.4.2 — Subcategories of `k`-truncated arrows -/

/-- The class of `k`-truncated morphisms in a quasicategory `X` (HTT Definition 5.5.6.8 /
Notation 6.4.4.2). -/
@[expose] def truncatedMorphismClass (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv f)) }

/-- Membership in `truncatedMorphismClass k X` unfolds to `IsTruncatedMorphism k`. -/
theorem mem_truncatedMorphismClass_iff {X : SSet.{u}} [X.Quasicategory] (k : ℤ)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    f ∈ truncatedMorphismClass k X ↔
      IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv f)) :=
  Iff.rfl

/-- Membership of an arrow vertex in `truncatedMorphismClass k X` agrees with
`IsTruncatedMorphism k (arrowVertexEdge v)`. -/
theorem mem_truncatedMorphismClass_arrowVertexEquiv_iff {X : SSet.{u}} [X.Quasicategory]
    (k : ℤ) (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    arrowVertexEquiv X v ∈ truncatedMorphismClass k X ↔
      IsTruncatedMorphism k (arrowVertexEdge v) :=
  TruncatedCoproductMorphisms.truncatedEdge_arrowVertex k v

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

/-- **HTT Remark 5.5.6.12.** The class of `k`-truncated morphisms in any quasicategory is stable
under pullbacks (`IsPullbackStableArrowClass`). -/
theorem isPullbackStableArrowClass_truncatedMorphismClass (k : ℤ) (X : SSet.{u})
    [X.Quasicategory] :
    IsPullbackStableArrowClass (truncatedMorphismClass k X) := by
  intro F hlim hf
  rw [mem_truncatedMorphismClass_arrowVertexEquiv_iff, yonedaEquiv_δ_comp_eq_app] at hf ⊢
  exact hlim.isTruncatedMorphism_of_pullback hf

/-- **HTT Notation 6.4.4.2.** The full subcategory `𝒪_X^k ⊆ Fun(Δ¹, X)` spanned by `k`-truncated
morphisms (for `n : ℕ`, take `k = (n : ℤ) - 2`). -/
abbrev truncatedArrowFullSubcategory (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex :=
  arrowClassFullSubcategory (truncatedMorphismClass k X)

/-- Target evaluation `𝒪_X^k → X` on `k`-truncated morphisms (HTT Notation 6.4.4.2). -/
abbrev truncatedArrowTarget (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    (truncatedArrowFullSubcategory k X : SSet.{u}) ⟶ X :=
  arrowClassTarget (truncatedMorphismClass k X)

/-- **HTT Notation 6.4.4.2.** The subcategory `𝒪_X^{(k)} ⊆ 𝒪_X^k` whose objects are `k`-truncated
morphisms and whose morphisms are pullback squares. -/
abbrev truncatedArrowPullbackSubcategory (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    (truncatedArrowFullSubcategory k X : SSet.{u}).Subcomplex :=
  arrowClassPullbackSubcategory (truncatedMorphismClass k X)

/-- Target evaluation `𝒪_X^{(k)} → X` on `k`-truncated morphisms and pullback squares
(HTT Notation 6.4.4.2). -/
abbrev truncatedArrowPullbackTarget (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶ X :=
  arrowClassPullbackTarget (truncatedMorphismClass k X)

/-- Target evaluation `𝒪_X^k → X` is a Cartesian fibration whenever `X` admits pullbacks
(HTT Notation 6.1.3.4 / 6.4.4.2). -/
theorem isCartesianFibration_truncatedArrowTarget {X : SSet.{u}} [X.Quasicategory] (k : ℤ)
    (hp : IsCartesianFibration (arrowEndpoint X 1)) :
    IsCartesianFibration (truncatedArrowTarget k X) :=
  isCartesianFibration_arrowClassTarget (isPullbackStableArrowClass_truncatedMorphismClass k X)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp)

/-- Target evaluation `𝒪_X^{(k)} → X` is a right fibration whenever `X` admits pullbacks
(HTT Notation 6.1.3.4 / 6.4.4.2). -/
theorem isRightFibration_truncatedArrowPullbackTarget {X : SSet.{u}} [X.Quasicategory] (k : ℤ)
    (hp : IsCartesianFibration (arrowEndpoint X 1)) :
    IsRightFibration (truncatedArrowPullbackTarget k X) :=
  isRightFibration_arrowClassPullbackTarget (isPullbackStableArrowClass_truncatedMorphismClass k X)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp)

/-! ### Section 2: Conditions of HTT Theorem 6.4.4.5 -/

/-- The corner vertex `(i, j)` of the square `Δ[1] ⊗ Δ[1]`. -/
@[expose] def squareCorner (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The top horizontal edge `(0,0) → (1,0)` of `Δ[1] ⊗ Δ[1]`. -/
@[expose] def squareTop : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The left vertical edge `(0,0) → (0,1)` of `Δ[1] ⊗ Δ[1]`. -/
@[expose] def squareLeft : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

/-- The right vertical edge `(1,0) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
@[expose] def squareRight : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

/-- The bottom horizontal edge `(0,1) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
@[expose] def squareBottom : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- **Fixed-shape descent for `k`-truncated morphisms** (the fixed-shape core of HTT Theorem
6.4.4.5(5)). -/
@[expose] def HasTruncatedDescentOfShape (k : ℤ) (K X : SSet.{u}) [X.Quasicategory] : Prop :=
  ∀ α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
    IsColimitDiagram (α ≫ arrowEndpoint X 0) →
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (∀ x : K _⦋0⦌, IsTruncatedMorphism k
      (arrowVertexEdge ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) x))) →
    IsCartesianTransformation α ∧
      IsTruncatedMorphism k
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α)))

/-- **HTT Theorem 6.4.4.5(1).** Pushout descent of Cartesian transformations of `k`-truncated
morphisms in `Fun(Δ¹, X)`: if a pushout square in `Fun(Δ¹, X)` has `k`-truncated span vertices
and Cartesian north and west edges, then its east and south edges are Cartesian. -/
@[expose] def HasTruncatedPushoutDescent (k : ℤ) (X : SSet.{u}) [X.Quasicategory] : Prop :=
  ∀ s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
    IsPushoutSquare s →
    IsCartesianEdge (arrowEndpoint X 1) (squareTop ≫ s) →
    IsCartesianEdge (arrowEndpoint X 1) (squareLeft ≫ s) →
    IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (squareCorner 0 0))) →
    IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (squareCorner 1 0))) →
    IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (squareCorner 0 1))) →
    IsCartesianEdge (arrowEndpoint X 1) (squareRight ≫ s) ∧
      IsCartesianEdge (arrowEndpoint X 1) (squareBottom ≫ s)

/-- Stability of a class of morphisms under `w`-small coproducts (HTT Lemma 6.1.3.7(3)). -/
@[expose] def IsCoproductStableArrowClass {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ (I : Type u) [Small.{w} I] (q : CoproductArrow I X),
    IsColimitDiagram (q ≫ arrowEndpoint X 0) →
    IsColimitDiagram (q ≫ arrowEndpoint X 1) →
    (∀ i : I, arrowVertexEquiv X (summandVertex q i) ∈ S) →
    arrowVertexEquiv X (apexVertex q) ∈ S

/-- **HTT Definition 6.1.3.8 / Lemma 6.1.3.7(3).** A class `S` of morphisms in `X` is local (at
smallness bound `w`) if it is stable under pullbacks, stable under `w`-small coproducts, and
satisfies pushout descent in `Fun(Δ¹, X)` (both outgoing edges are Cartesian and the pushout apex
belongs to `S`). -/
@[expose] def IsLocalArrowClass {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  IsPullbackStableArrowClass S ∧
    IsCoproductStableArrowClass.{u, w} S ∧
    ∀ s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsPushoutSquare s →
      IsCartesianEdge (arrowEndpoint X 1) (squareTop ≫ s) →
      IsCartesianEdge (arrowEndpoint X 1) (squareLeft ≫ s) →
      arrowVertexEquiv X (s.app (op ⦋0⦌) (squareCorner 0 0)) ∈ S →
      arrowVertexEquiv X (s.app (op ⦋0⦌) (squareCorner 1 0)) ∈ S →
      arrowVertexEquiv X (s.app (op ⦋0⦌) (squareCorner 0 1)) ∈ S →
      IsCartesianEdge (arrowEndpoint X 1) (squareRight ≫ s) ∧
        IsCartesianEdge (arrowEndpoint X 1) (squareBottom ≫ s) ∧
        arrowVertexEquiv X (s.app (op ⦋0⦌) (squareCorner 1 1)) ∈ S

/-- The canonical classifying functor `(Xᵒᵖ)↑ → 𝒮` of the right fibration `𝒪_X^{(k)} → X`
obtained from HTT Corollary 3.3.2.8 (`smallLeftFibrationDiagram`). -/
@[expose] def truncatedRightFibrationClassifier (k : ℤ) (X : SSet.{u}) [X.Quasicategory] :
    (SSet.uliftFunctor.{u + 1, u}).obj X.op ⟶ spaces.{u} :=
  smallLeftFibrationDiagram (SSet.opFunctor.map (truncatedArrowPullbackTarget k X))

/-- The canonical universe-lift comparison `L.obj (K◁) ⟶ (L.obj K)◁` is an isomorphism. -/
theorem isIso_uliftLeftConeProjection_id (K : SSet.{u}) :
    IsIso (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K))) := by
  unfold uliftLeftConeProjection
  rw [(SSet.uliftFunctor.{u + 1, u}).map_id, Category.id_comp]
  infer_instance

/-- **HTT Theorem 6.4.4.5(4).** A functor `χ : (Xᵒᵖ)↑ → 𝒮` preserves all `w`-small limits (i.e.,
carries every `w`-small colimit cocone `q : K▷ → X` to a limit cone in `spaces.{u}`). -/
@[expose] def PreservesSmallColimitsAsSpaceLimits {X : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj X.op ⟶ spaces.{u}) : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (q : simplicialRightCone K ⟶ X),
    IsColimitDiagram q →
    letI : IsIso (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) :=
      isIso_uliftLeftConeProjection_id K.op
    IsLimitDiagram
      (inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (oppositeCoconeDiagram q) ≫ χ)

/-- **HTT Theorem 6.4.4.5(4) (for the canonical classifier).** The canonical functor classifying
the right fibration `𝒪_X^{(k)} → X` preserves all `w`-small limits. -/
@[expose] def RightFibrationClassifierPreservesSmallLimits (k : ℤ) (X : SSet.{u})
    [X.Quasicategory] : Prop :=
  PreservesSmallColimitsAsSpaceLimits.{u, w} (truncatedRightFibrationClassifier k X)

/-- **HTT Theorem 6.4.4.5(5) (printed form).** For every `w`-small simplicial set `K`, colimit
descent holds for `k`-truncated morphisms of shape `K`. -/
@[expose] def HasSmallTruncatedDescent (k : ℤ) (X : SSet.{u}) [X.Quasicategory] : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K], HasTruncatedDescentOfShape k K X

/-- **HTT Theorem 6.4.4.5(5) (biconditional form).** For every `w`-small simplicial set `K` and
natural transformation `α : p → q` with `q` a colimit diagram and `α|_K` Cartesian and vertexwise
`k`-truncated, `p` is a colimit diagram if and only if `α` is Cartesian and `α(∞)` is
`k`-truncated. -/
@[expose] def HasSmallTruncatedDescentIff (k : ℤ) (X : SSet.{u}) [X.Quasicategory] : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X),
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (∀ x : K _⦋0⦌, IsTruncatedMorphism k
      (arrowVertexEdge ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) x))) →
    (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔
      IsCartesianTransformation α ∧
        IsTruncatedMorphism k
          (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α))))

/-! ### Section 3: Key Lemma A — Truncatedness of the apex of a Cartesian transformation -/

private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev Ar (X : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj X

/-- A Cartesian transformation on a general shape `A`, pulled back against itself pointwise via
`exists_pointwiseCartesianLift`, yields a Cartesian projection `p ×_q p → p`. -/
private theorem isCartesianTransformation_selfPullback_fst {A X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (α : A ⟶ Ar X) (g : A ⟶ Ar (Ar X))
    (hgP : g ≫ (ihom Interval).map (arrowEndpoint X 1) = α)
    (hgC : ∀ x : A _⦋0⦌,
      IsCartesianEdge (arrowEndpoint X 1) (arrowVertexEquiv (Ar X) (g.app (op ⦋0⦌) x)))
    (hα : IsCartesianTransformation α) :
    IsCartesianTransformation (g ≫ (ihom Interval).map (arrowEndpoint X 0)) := by
  refine (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ ?_
  rw [← Category.assoc]
  apply TruncatedCoproductMorphisms.three_faces hp (e ≫ g)
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hgC _
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hgC _
  · rw [Category.assoc, hgP]
    exact (isCartesianTransformation_iff_cartesianEdges α).1 hα e

set_option maxHeartbeats 600000 in
/-- Constructing the diagonal transformation `d : A → Ar X` of a Cartesian transformation `α`
together with the proof that `d` is itself a Cartesian transformation. -/
private theorem exists_cartesian_diagonalTransformation {A X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (α : A ⟶ Ar X) (hα : IsCartesianTransformation α) :
    ∃ d : A ⟶ Ar X,
      IsCartesianTransformation d ∧
      d ≫ arrowEndpoint X 0 = α ≫ arrowEndpoint X 0 ∧
      ∃ a : A ⟶ Ar X,
        IsCartesianTransformation a ∧
        a ≫ arrowEndpoint X 1 = α ≫ arrowEndpoint X 0 ∧
        d ≫ arrowEndpoint X 1 = a ≫ arrowEndpoint X 0 ∧
        ∀ (k : ℤ) (_ : -1 ≤ k) (x : A _⦋0⦌),
          IsTruncatedMorphism k (arrowVertexEdge (α.app (op ⦋0⦌) x)) ↔
            IsTruncatedMorphism (k - 1) (arrowVertexEdge (d.app (op ⦋0⦌) x)) := by
  obtain ⟨g, hgP, hgT, hgC⟩ :=
    TruncatedCoproductMorphisms.exists_pointwiseCartesianLift hp α α rfl
  let a := g ≫ (ihom Interval).map (arrowEndpoint X 0)
  have ha : IsCartesianTransformation a :=
    isCartesianTransformation_selfPullback_fst hp α g hgP hgC hα
  have haT : a ≫ arrowEndpoint X 1 = α ≫ arrowEndpoint X 0 := by
    change (g ≫ (ihom Interval).map (arrowEndpoint X 0)) ≫ arrowEndpoint X 1 = _
    rw [Category.assoc, TruncatedCoproductMorphisms.arrowEndpoint_map, ← Category.assoc, hgT]
  have haS : a ≫ arrowEndpoint X 0 = (g ≫ arrowEndpoint (Ar X) 0) ≫ arrowEndpoint X 0 := by
    change (g ≫ (ihom Interval).map (arrowEndpoint X 0)) ≫ arrowEndpoint X 0 = _
    rw [Category.assoc, TruncatedCoproductMorphisms.arrowEndpoint_map, ← Category.assoc]
  -- Build the diagonal in `Fun(A, X)` directly so we retain its triangle with `a` and `id`.
  let D := (ihom A).obj X
  let : D.Quasicategory := functorSimplicialSet_quasicategory A X
  let F := TruncatedCoproductMorphisms.diagramSquare g
  let s := arrowCoherentSquare F
  let f := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.transposeCylinder α))
  have hf : SSet.yonedaEquiv.symm f.edge = SSet.transposeCylinder α :=
    (congrArg SSet.yonedaEquiv.symm (SSet.Edge.mk'_edge _)).trans (Equiv.symm_apply_apply _ _)
  have hs : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ s =
      cospanDiag f :=
    TruncatedCoproductMorphisms.coherentSquare_cospan F f
      (by rw [hf, TruncatedCoproductMorphisms.diagramSquare_endpoint, hgP])
      (by rw [hf, TruncatedCoproductMorphisms.diagramSquare_target, hgT])
  have hsx (x : A _⦋0⦌) : IsLimitDiagram (s ≫ evalAtVertex x X) := by
    have he : arrowCoherentSquare (F ≫ (ihom Interval).map (evalAtVertex x X)) =
        s ≫ evalAtVertex x X := by
      simp only [s, arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
    rw [← he, TruncatedCoproductMorphisms.diagramSquare_eval]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 (hgC x)
  let v := (simplicialOvercategoryVertexEquiv (cospanDiag f)).symm ⟨s, hs⟩
  have hv : IsInfinityLimit (cospanDiag f) v := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact limitDiagram_of_pointwise s hsx
  obtain ⟨e, he₀, he₁⟩ := IsFinal.exists_hom hv (selfPullbackVertex f)
  let E : (simplicialOvercategory (cospanDiag f)).Edge (selfPullbackVertex f) v :=
    SSet.Edge.mk e he₀ he₁
  let π := simplicialOvercategoryProjection (cospanDiag f)
  let d := SSet.yonedaEquiv.symm (E.map π).edge
  have hd₀ : stdSimplex.δ (1 : Fin 2) ≫ d =
      TruncatedCoproductMorphisms.diagramPoint (α ≫ arrowEndpoint X 0) := by
    change stdSimplex.δ (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm (E.map π).edge) = _
    rw [(E.map π).δ_one_yonedaEquiv_symm, selfPullbackVertex_projection, ← f.δ_one_yonedaEquiv_symm,
      hf, TruncatedCoproductMorphisms.transpose_at_face]
    rfl
  have hd₁ : stdSimplex.δ (0 : Fin 2) ≫ d =
      TruncatedCoproductMorphisms.diagramPoint (a ≫ arrowEndpoint X 0) := by
    change stdSimplex.δ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm (E.map π).edge) = _
    rw [(E.map π).δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp]
    have hV : SSet.yonedaEquiv.symm v ≫ π =
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Λ[2, 2] ≫ s :=
      TruncatedCoproductMorphisms.coneVertex_projection s hs
    rw [hV]
    change _ ≫ arrowCoherentSquare (TruncatedCoproductMorphisms.diagramSquare g) = _
    rw [TruncatedCoproductMorphisms.coherentSquare_apex,
      TruncatedCoproductMorphisms.diagramSquare_endpoint,
      TruncatedCoproductMorphisms.transpose_at_face, haS]
    rfl
  let d' := SSet.transposeCylinder d
  have hd (i : Fin 2) :
      stdSimplex.δ i ≫ d = TruncatedCoproductMorphisms.diagramPoint (d' ≫ arrowEndpoint X (1 - i)) := by
    have he := TruncatedCoproductMorphisms.transpose_at_face d' i
    rw [SSet.transposeCylinder_twice] at he
    exact he
  -- Extract the 2-simplex `σ : Δ[2] ⟶ D` witnessing `d ≫ a_raw = id_p` from `E`.
  let ConeMap : simplicialJoin Interval (Λ[2, 2] : SSet.{u}) ⟶ D :=
    (simplicialOvercategoryHomEquiv (cospanDiag f) Interval (SSet.yonedaEquiv.symm E.edge)).val
  let v₀ : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}) :=
    stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂
  let σ : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Interval ×ₘ v₀) ≫ ConeMap
  have hConeFace (b : Fin 2) (r : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ D)
      (hr : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ r = cospanDiag f)
      (hb : stdSimplex.δ b ≫ SSet.yonedaEquiv.symm E.edge =
        SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv (cospanDiag f)).symm ⟨r, hr⟩)) :
      simplicialJoinBifunctor.map (stdSimplex.δ b ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫ ConeMap = r := by
    change simplicialJoinBifunctor.map (stdSimplex.δ b ×ₘ 𝟙 _) ≫
      (simplicialOvercategoryHomEquiv (cospanDiag f) Interval (SSet.yonedaEquiv.symm E.edge)).val = r
    rw [← simplicialOvercategoryHomEquiv_naturality, hb,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hFaceSrc : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
      ConeMap = selfPullbackCone f :=
    hConeFace 1 (selfPullbackCone f) (simplicialJoinInr_selfPullbackCone f) (by
      rw [E.δ_one_yonedaEquiv_symm]; rfl)
  have hFaceTgt : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
      ConeMap = s :=
    hConeFace 0 s hs E.δ_zero_yonedaEquiv_symm
  have hLeft : ((simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)) ≫ cospanConeProductIso.hom =
      upperSide := by
    have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₁₂) := by
      rw [← CategoryTheory.Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp]
    have h2 : (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) =
        stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hn := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
      have hnat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) := by
        rw [CategoryTheory.Functor.map_id] at hn
        exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      exact congrArg stdSimplex.map (by decide)
    calc
      ((simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)) ≫ cospanConeProductIso.hom
        = (((simplicialJoinStdIso.{u} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₁₂)) ≫
            cospanConeProductIso.hom := by rw [h1, ← Category.assoc]
      _ = stdSimplex.δ (2 : Fin 3) ≫
            (cospanConeTriangle horn₂₂.ι₁₂ ≫ cospanConeProductIso.hom) := by
            dsimp only [cospanConeTriangle]
            rw [h2]; simp only [Category.assoc]; rfl
      _ = upperSide := by
            rw [cospanConeProductIso_triangleOne, DisjointCoproductPullback.squareTriangle_first_one]
  have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = d := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        simplicialJoinInl Interval Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [σ]
    rw [← Category.assoc, hInl, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Interval (Λ[2, 2] : SSet.{u}) ≫
      ConeMap = SSet.yonedaEquiv.symm (E.map π).edge
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
    rfl
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.transposeCylinder a := by
    have hD0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      have hnat : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) := by
        rw [CategoryTheory.Functor.map_id] at hn
        exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      exact congrArg stdSimplex.map (by decide)
    have hComm :
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 Interval ×ₘ v₀) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
      simp only [← CategoryTheory.Functor.map_comp, CategoryTheory.prod_comp,
        Category.id_comp, Category.comp_id]
    dsimp only [σ]
    rw [← Category.assoc, hD0, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), hComm, Category.assoc, hFaceTgt]
    calc
      (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀) ≫ s
        = (((simplicialJoinStdIso.{u} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)) ≫
            cospanConeProductIso.hom) ≫ asCylinder F := by
            simp only [s, arrowCoherentSquare, Category.assoc]
      _ = upperSide ≫ asCylinder F := by rw [hLeft]
      _ = SSet.transposeCylinder a := by
            rw [DisjointCoproductPullback.cylinder_horizontal 0,
              ← TruncatedCoproductMorphisms.diagramSquare_endpoint g 0]
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      stdSimplex.isTerminalObj₀.from Interval ≫
        TruncatedCoproductMorphisms.diagramPoint (α ≫ arrowEndpoint X 0) := by
    have hD1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      have hnat : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) := by
        rw [CategoryTheory.Functor.map_id] at hn
        exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      exact congrArg stdSimplex.map (by decide)
    have hComm :
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 Interval ×ₘ v₀) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
      simp only [← CategoryTheory.Functor.map_comp, CategoryTheory.prod_comp,
        Category.id_comp, Category.comp_id]
    dsimp only [σ]
    rw [← Category.assoc, hD1, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), hComm, Category.assoc, hFaceSrc,
      ← arrowCoherentSquare_minSquare]
    have hstep : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀) ≫
          arrowCoherentSquare (minSquare (SSet.yonedaEquiv.symm f.edge)) =
        upperSide ≫ asCylinder (minSquare (SSet.yonedaEquiv.symm f.edge)) := by
      calc
        _ = (((simplicialJoinStdIso.{u} 0 0).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₀)) ≫
              cospanConeProductIso.hom) ≫ asCylinder (minSquare (SSet.yonedaEquiv.symm f.edge)) := by
              simp only [arrowCoherentSquare, Category.assoc]
        _ = _ := by rw [hLeft]
    rw [hstep, DisjointCoproductPullback.cylinder_horizontal 0]
    change minSquare (SSet.yonedaEquiv.symm f.edge) ≫ arrowEndpoint D 0 = _
    rw [MonomorphismCriteria.curry_arrowEndpoint_eq, minSquare, uncurry_curry, ← Category.assoc]
    have hm : leftCylinderEndpoint (0 : Fin 2) Interval ≫ squareMin =
        stdSimplex.isTerminalObj₀.from Interval ≫ stdSimplex.δ 1 := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j <;> (with_unfolding_all rfl)
    change (leftCylinderEndpoint 0 Interval ≫ squareMin) ≫ SSet.yonedaEquiv.symm f.edge = _
    rw [hm, Category.assoc, hf, TruncatedCoproductMorphisms.transpose_at_face]
    rfl
  -- Now prove `IsCartesianTransformation d'` by evaluating `σ` along every edge `u : Δ[1] ⟶ A`.
  have hdCart : IsCartesianTransformation d' := by
    refine (isCartesianTransformation_iff_cartesianEdges d').2 fun u ↦ ?_
    let σu : (Δ[2] : SSet.{u}) ⟶ Ar X := σ ≫ (pre u).app X
    have hEval (m : Interval ⟶ D) :
        m ≫ (pre u).app X = arrowTranspose (u ≫ SSet.transposeCylinder m) := by
      apply uncurry_injective
      rw [uncurry_pre_app, arrowTranspose, uncurry_curry, uncurry_natural_left,
        SSet.transposeCylinder, uncurry_curry]
      simp only [← Category.assoc]
      congr 1
    have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ σu = arrowTranspose (u ≫ a) := by
      dsimp only [σu]
      rw [← Category.assoc, hσ₀, hEval, SSet.transposeCylinder_twice]
    have hFace2 : stdSimplex.δ (2 : Fin 3) ≫ σu = arrowTranspose (u ≫ d') := by
      dsimp only [σu]
      rw [← Category.assoc, hσ₂, hEval]
    have hFace1 : stdSimplex.δ (1 : Fin 3) ≫ σu =
        stdSimplex.isTerminalObj₀.from Interval ≫
          SSet.yonedaEquiv.symm ((arrowVertexEquiv X).symm (u ≫ α ≫ arrowEndpoint X 0)) := by
      dsimp only [σu]
      rw [← Category.assoc, hσ₁, Category.assoc]
      refine congrArg (stdSimplex.isTerminalObj₀.from Interval ≫ ·) ?_
      apply uncurry_injective
      rw [uncurry_pre_app, TruncatedCoproductMorphisms.diagramPoint, uncurry_curry,
        SSet.yonedaEquiv_symm_zero, uncurry_arrowVertexEquiv_symm]
      rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      simp only [Category.assoc]
    have hLast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ σu) := by
      rw [hFace0]
      exact (isCartesianEdge_arrowTranspose_iff _).2
        ((isCartesianTransformation_iff_cartesianEdges a).1 ha u)
    have hLong : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (1 : Fin 3) ≫ σu) := by
      rw [hFace1]
      exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
    have hFirst : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ σu) :=
      (hp.isCartesianEdge_first_iff_long σu hLast).2 hLong
    rw [hFace2] at hFirst
    exact (isCartesianEdge_arrowTranspose_iff _).1 hFirst
  -- Transfer the truncation degree iff from `exists_diagonalTransformation`'s exact same `d'`.
  refine ⟨d', hdCart, TruncatedCoproductMorphisms.diagramPoint_injective ((hd 1).symm.trans hd₀),
    a, ha, haT, TruncatedCoproductMorphisms.diagramPoint_injective ((hd 0).symm.trans hd₁), ?_⟩
  intro k hk x
  let r := evalAtVertex x X
  let f' := f.map r
  let P := TruncatedCoproductMorphisms.mapOvercategory
    (TruncatedCoproductMorphisms.cospanDiag_comp f r)
  have hs' : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ (s ≫ r) =
      cospanDiag f' := by
    rw [← Category.assoc, hs, TruncatedCoproductMorphisms.cospanDiag_comp]
  let v' := (simplicialOvercategoryVertexEquiv (cospanDiag f')).symm ⟨s ≫ r, hs'⟩
  have hv' : IsInfinityLimit (cospanDiag f') v' := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hsx x
  have hP₀ : P.app (op ⦋0⦌) (selfPullbackVertex f) = selfPullbackVertex f' := by
    unfold selfPullbackVertex
    rw [TruncatedCoproductMorphisms.mapOvercategory_vertex
      (TruncatedCoproductMorphisms.cospanDiag_comp f r) (selfPullbackCone f)
      (simplicialJoinInr_selfPullbackCone f) (by
        rw [← Category.assoc]
        exact (congrArg (· ≫ r) (simplicialJoinInr_selfPullbackCone f)).trans
          (TruncatedCoproductMorphisms.cospanDiag_comp f r))]
    congr 1
    exact Subtype.ext (TruncatedCoproductMorphisms.selfPullbackCone_comp f r)
  have hP₁ : P.app (op ⦋0⦌) v = v' :=
    TruncatedCoproductMorphisms.mapOvercategory_vertex
      (TruncatedCoproductMorphisms.cospanDiag_comp f r) s hs hs'
  let E' : (simplicialOvercategory (cospanDiag f')).Edge (selfPullbackVertex f') v' :=
    SSet.Edge.mk (E.map P).edge ((E.map P).src_eq.trans hP₀) ((E.map P).tgt_eq.trans hP₁)
  have hFP : SSet.yonedaEquiv.symm f'.edge = arrowVertexEquiv X (α.app (op ⦋0⦌) x) := by
    change SSet.yonedaEquiv.symm (f.map r).edge = _
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf,
      TruncatedCoproductMorphisms.transpose_at_vertex]
  have hEP : SSet.yonedaEquiv.symm
      (E'.map (simplicialOvercategoryProjection (cospanDiag f'))).edge =
      arrowVertexEquiv X (d'.app (op ⦋0⦌) x) := by
    change SSet.yonedaEquiv.symm
      ((E.map P).map (simplicialOvercategoryProjection (cospanDiag f'))).edge = _
    rw [SSet.Edge.map_edge, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      TruncatedCoproductMorphisms.mapOvercategory_projection, ← Category.assoc]
    have hD : SSet.yonedaEquiv.symm E.edge ≫ π = d := by
      change _ = SSet.yonedaEquiv.symm (E.map π).edge
      rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    rw [hD, ← TruncatedCoproductMorphisms.transpose_at_vertex]
    change d ≫ r = SSet.transposeCylinder (SSet.transposeCylinder d) ≫ r
    rw [SSet.transposeCylinder_twice]
  rw [← TruncatedCoproductMorphisms.truncatedEdge_arrowVertex,
    ← TruncatedCoproductMorphisms.truncatedEdge_arrowVertex, ← hFP, ← hEP,
    TruncatedCoproductMorphisms.truncatedEdge_edge, TruncatedCoproductMorphisms.truncatedEdge_edge]
  exact isTruncatedMorphism_iff_diagonal hk f' hv' E'

/-- **Truncatedness of the apex of a Cartesian transformation over a universal colimit.**
Let `K` be any shape for which `X` admits colimits and `HasUniversalColimitsOfShape K X`. If
`α : K▷ → Fun(Δ¹, X)` is a Cartesian transformation whose target is a colimit diagram and whose
components on `K` are `k`-truncated (`-2 ≤ k`), then its component at the cone point is also
`k`-truncated. -/
theorem isTruncatedMorphism_apex_of_isCartesianTransformation {K X : SSet.{u}} [X.Quasicategory]
    (hExist : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape K X) {k : ℤ} (hk : -2 ≤ k)
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hα : IsCartesianTransformation α)
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hK : ∀ x : K _⦋0⦌, IsTruncatedMorphism k
      (arrowVertexEdge ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) x))) :
    IsTruncatedMorphism k
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α))) := by
  have aux (n : ℕ) (β : simplicialRightCone K ⟶ Ar X)
      (hβ : IsCartesianTransformation β)
      (hβ₁ : IsColimitDiagram (β ≫ arrowEndpoint X 1))
      (hβK : ∀ x : K _⦋0⦌, IsTruncatedMorphism ((n : ℤ) - 2)
        (arrowVertexEdge ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) x))) :
      IsTruncatedMorphism ((n : ℤ) - 2)
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β))) := by
    induction n generalizing β with
    | zero =>
      have hβ₀ : IsColimitDiagram (β ≫ arrowEndpoint X 0) :=
        (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1 hExist).1 hUniv β hβ hβ₁
      exact (isTruncatedMorphism_neg_two_iff_isIso _).2
        (isIso_apex_of_isColimitDiagram β hβ₀ hβ₁ fun x ↦
          (isTruncatedMorphism_neg_two_iff_isIso _).1 (hβK x))
    | succ n ih =>
      have hβ₀ : IsColimitDiagram (β ≫ arrowEndpoint X 0) :=
        (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1 hExist).1 hUniv β hβ hβ₁
      obtain ⟨d, hdCart, -, a, haCart, haT, hd₁, hdTrunc⟩ :=
        exists_cartesian_diagonalTransformation hUniv.1 β hβ
      have ha₀ : IsColimitDiagram (a ≫ arrowEndpoint X 0) :=
        (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1 hExist).1
          hUniv a haCart (haT.symm ▸ hβ₀)
      have hDeg : (↑(n + 1) : ℤ) - 2 - 1 = (n : ℤ) - 2 := by omega
      have hApexEq (γ : simplicialRightCone K ⟶ Ar X) :
          SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ γ) =
            γ.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K)) := by
        rw [SSet.yonedaEquiv_comp]
      rw [hApexEq β]
      refine (hdTrunc _ (by omega) _).2 ?_
      rw [hDeg, ← hApexEq d]
      refine ih d hdCart (hd₁.symm ▸ ha₀) fun x ↦ ?_
      have hVertEq (γ : simplicialRightCone K ⟶ Ar X) :
          (simplicialRightConeDiagram.app K ≫ γ).app (op ⦋0⦌) x =
            γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) x) := rfl
      rw [hVertEq d, ← hDeg]
      exact (hdTrunc _ (by omega) _).1 (hVertEq β ▸ hβK x)
  have hIdx : ((k + 2).toNat : ℤ) - 2 = k := by omega
  rw [← hIdx] at hK ⊢
  exact aux _ α hα h₁ hK

/-! ### Section 4: Pushout descent `(1)`, localness `(2)`, and small-colimit descent `(5)` -/

/-- The radial edge from a base vertex `x : K _⦋0⦌` to the cone point of `K▷`. -/
private def rightConeRadialEdge (K : SSet.{u}) (x : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem rightConeRadialEdge_naturality {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    rightConeRadialEdge K x ≫ simplicialRightConeFunctor.map f =
      rightConeRadialEdge L (f.app (op ⦋0⦌) x) := by
  change ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) = _
  rw [Category.assoc, ← simplicialJoinBifunctor.map_comp, CategoryTheory.prod_comp,
    Category.id_comp, SSet.const_comp]
  rfl

/-- A transformation on `K▷` is Cartesian if its restriction to `K` is Cartesian and every radial
edge `x → ∞` is Cartesian. -/
private theorem isCartesianTransformation_rightCone_of_radial {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (α : simplicialRightCone K ⟶ Ar X)
    (hK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α))
    (hRad : ∀ x : K _⦋0⦌, IsCartesianEdge (arrowEndpoint X 1) (rightConeRadialEdge K x ≫ α)) :
    IsCartesianTransformation α := by
  refine (isCartesianTransformation_iff_cartesianEdges α).2 fun e ↦ ?_
  rcases HigherToposTheory.simplicialJoin_edge_cases (SSet.yonedaEquiv e) with
    ⟨eK, heK⟩ | ⟨e0, he0⟩ | ⟨x, y, hxy⟩
  · have hEq : e = SSet.yonedaEquiv.symm eK ≫ simplicialRightConeDiagram.app K := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact heK.symm
    rw [hEq, Category.assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hK (SSet.yonedaEquiv.symm eK)
  · have hEq : e = stdSimplex.isTerminalObj₀.from Interval ≫
        simplicialRightConePoint.app K := by
      apply SSet.yonedaEquiv.injective
      have h0 : SSet.yonedaEquiv.symm e0 = stdSimplex.isTerminalObj₀.from Interval :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [SSet.yonedaEquiv_comp, ← h0]
      change SSet.yonedaEquiv e = (simplicialJoinInr K Δ[0]).app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e0))
      rw [Equiv.apply_symm_apply]
      exact he0.symm
    rw [hEq, Category.assoc]
    exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
  · have hy : SSet.const y = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEq : e = rightConeRadialEdge K x := by
      apply SSet.yonedaEquiv.injective
      refine hxy.symm.trans ?_
      dsimp only [rightConeRadialEdge]
      rw [hy]
      rfl
    rw [hEq]
    exact hRad x

/-- Colimits in `Fun(Δ¹, X)` are detected pointwise at the two endpoints `0` and `1` whenever `X`
admits colimits of shape `K`. -/
private theorem isColimitDiagram_arrow_iff {K X : SSet.{u}} [X.Quasicategory]
    (hColim : ∀ d : K ⟶ X, ∃ q : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q)
    (α : simplicialRightCone K ⟶ Ar X) :
    IsColimitDiagram α ↔
      IsColimitDiagram (α ≫ arrowEndpoint X 0) ∧ IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
  have hiff := isColimitDiagram_functorSimplicialSet_iff (S := Interval) (D := X) α
    (fun s ↦ hColim _)
  have ev (i : Fin 2) : evalAtVertex (stdSimplex.obj₀Equiv.symm i : Interval _⦋0⦌) X =
      arrowEndpoint X i := rfl
  rw [hiff]
  constructor
  · intro h
    exact ⟨ev 0 ▸ h _, ev 1 ▸ h _⟩
  · rintro ⟨h₀, h₁⟩ s
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (ev 0).symm ▸ h₀
    · exact (ev 1).symm ▸ h₁

/-- Colimit existence in `Fun(Δ¹, X)` from pointwise colimit existence in `X`. -/
private theorem exists_colimitDiagram_arrow {K X : SSet.{u}} [X.Quasicategory]
    (hColim : ∀ d : K ⟶ X, ∃ q : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q)
    (p : K ⟶ Ar X) :
    ∃ q : simplicialRightCone K ⟶ Ar X,
      simplicialRightConeDiagram.app K ≫ q = p ∧
      IsColimitDiagram q ∧
      IsColimitDiagram (q ≫ arrowEndpoint X 0) ∧
      IsColimitDiagram (q ≫ arrowEndpoint X 1) := by
  obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_functorSimplicialSet (S := Interval) (D := X) p
    (fun s ↦ hColim _)
  have hpt := (isColimitDiagram_arrow_iff hColim q).1 hcol
  exact ⟨q, hq, hcol, hpt.1, hpt.2⟩

/-- Every `w`-small colimit existence implies existence of `IsInfinityColimit` vertices. -/
private theorem exists_isInfinityColimit_of_admits {K X : SSet.{u}}
    (h : ∀ d : K ⟶ X, ∃ q : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q)
    (d : K ⟶ X) : ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hcol⟩ := h d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-! #### Equivalence of pushout descent `(1)` with `Λ[2, 0]`-descent and localness `(2)` -/

private theorem squareTop_eq_upperSide : squareTop.{u} = upperSide.{u} := rfl
private theorem squareLeft_eq_leftSide : squareLeft.{u} = DisjointCoproductPullback.leftSide.{u} := rfl
private theorem squareRight_eq_rightSide : squareRight.{u} = rightSide.{u} := rfl
private theorem squareBottom_eq_bottomSide : squareBottom.{u} = bottomSide.{u} := rfl

/-- Classification of 1-simplices of `Δ[1] ⊗ Δ[1]`: every edge is one of the four sides, the
diagonal, or a degenerate edge. -/
private theorem isCartesianTransformation_square_iff {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ Ar X) :
    IsCartesianTransformation s ↔
      IsCartesianEdge (arrowEndpoint X 1) (squareTop ≫ s) ∧
      IsCartesianEdge (arrowEndpoint X 1) (squareLeft ≫ s) ∧
      IsCartesianEdge (arrowEndpoint X 1) (squareRight ≫ s) ∧
      IsCartesianEdge (arrowEndpoint X 1) (squareBottom ≫ s) := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  constructor
  · intro h
    exact ⟨h squareTop, h squareLeft, h squareRight, h squareBottom⟩
  · rintro ⟨hT, hL, hR, hB⟩ e
    have hDiag : IsCartesianEdge (arrowEndpoint X 1)
        (stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 ≫ s) := by
      have h1 := (hp.isCartesianEdge_first_iff_long (squareTriangle 1 ≫ s) (by
        rw [← Category.assoc, DisjointCoproductPullback.squareTriangle_last_one]
        exact hR)).1 (by
        rw [← Category.assoc, DisjointCoproductPullback.squareTriangle_first_one]
        exact hT)
      exact h1
    -- Inspect the two coordinates `a, b : Δ[1] ⟶ Δ[1]` of `e : Δ[1] ⟶ Δ[1] ⊗ Δ[1]`.
    let a : Interval ⟶ Interval := e ≫ fst _ _
    let b : Interval ⟶ Interval := e ≫ snd _ _
    have he : e = lift a b := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [a, b]
    have hcases (g : Interval ⟶ Interval) :
        g = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
        g = SSet.const (stdSimplex.obj₀Equiv.symm 1) ∨
        g = 𝟙 Interval := by
      let f := stdSimplex.asOrderHom (SSet.yonedaEquiv g)
      have hle : f 0 ≤ f 1 := f.monotone (by decide : (0 : Fin 2) ≤ 1)
      generalize hf0 : f 0 = i0
      generalize hf1 : f 1 = i1
      fin_cases i0 <;> fin_cases i1
      · left
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
        fin_cases j
        · exact hf0
        · exact hf1
      · right; right
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
        fin_cases j
        · exact hf0
        · exact hf1
      · rw [hf0, hf1] at hle; exact absurd hle (by decide)
      · right; left
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
        fin_cases j
        · exact hf0
        · exact hf1
    have hlift_const (i j : Fin 2) :
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) =
          stdSimplex.isTerminalObj₀.from Interval ≫ SSet.const (squareCorner i j) := by
      apply CartesianMonoidalCategory.hom_ext <;>
      · apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro t; rfl
    rw [he]
    rcases hcases a with ha | ha | ha <;> rcases hcases b with hb | hb | hb <;>
      rw [ha, hb]
    · rw [hlift_const 0 0, Category.assoc]
      exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
    · rw [hlift_const 0 1, Category.assoc]
      exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
    · exact hL
    · rw [hlift_const 1 0, Category.assoc]
      exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
    · rw [hlift_const 1 1, Category.assoc]
      exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
    · exact hR
    · exact hT
    · exact hB
    · have hdiagEq : lift (𝟙 Interval) (𝟙 Interval) = stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 := by
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext; intro j; fin_cases j <;> rfl
      rw [hdiagEq, Category.assoc]
      exact hDiag

/-- The horn `Λ[2, 0]` inclusion into `Δ[1] ⊗ Δ[1]` hits the corners `(0,0)`, `(1,0)`, `(0,1)`. -/
private theorem horn20_vertex_image (v : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (DisjointCoproductPullback.squareBase.{u}).app (op ⦋0⦌) v = squareCorner 0 0 ∨
    (DisjointCoproductPullback.squareBase.{u}).app (op ⦋0⦌) v = squareCorner 1 0 ∨
    (DisjointCoproductPullback.squareBase.{u}).app (op ⦋0⦌) v = squareCorner 0 1 := by
  have h01 : (horn₂₀.ι₀₁.{u} ≫ DisjointCoproductPullback.squareBase).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = squareCorner 0 0 := by
    rw [DisjointCoproductPullback.squareBase_first]; rfl
  have h10 : (horn₂₀.ι₀₁.{u} ≫ DisjointCoproductPullback.squareBase).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = squareCorner 1 0 := by
    rw [DisjointCoproductPullback.squareBase_first]; rfl
  have h02 : (horn₂₀.ι₀₂.{u} ≫ DisjointCoproductPullback.squareBase).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = squareCorner 0 1 := by
    rw [DisjointCoproductPullback.squareBase_second]; rfl
  generalize hk : stdSimplex.obj₀Equiv v.val = k
  have hv : v.val = stdSimplex.obj₀Equiv.symm k := by
    rw [← hk, Equiv.symm_apply_apply]
  fin_cases k
  · left
    have he : v = (horn₂₀.ι₀₁.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Subtype.ext; rw [hv]; rfl
    rw [he]; exact h01
  · right; left
    have he : v = (horn₂₀.ι₀₁.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      apply Subtype.ext; rw [hv]; rfl
    rw [he]; exact h10
  · right; right
    have he : v = (horn₂₀.ι₀₂.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      apply Subtype.ext; rw [hv]; rfl
    rw [he]; exact h02

/-- On `Λ[2, 0]`, Cartesianness of a transformation is equivalent to Cartesianness of its two
legs `horn₂₀.ι₀₁` and `horn₂₀.ι₀₂`. -/
private theorem isCartesianTransformation_horn20_iff {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (p : (Λ[2, 0] : SSet.{u}) ⟶ Ar X) :
    IsCartesianTransformation p ↔
      IsCartesianEdge (arrowEndpoint X 1) (horn₂₀.ι₀₁ ≫ p) ∧
      IsCartesianEdge (arrowEndpoint X 1) (horn₂₀.ι₀₂ ≫ p) := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  constructor
  · intro h
    exact ⟨h horn₂₀.ι₀₁, h horn₂₀.ι₀₂⟩
  · rintro ⟨h₁, h₂⟩ e
    let g := stdSimplex.asOrderHom (SSet.yonedaEquiv (e ≫ (horn 2 (0 : Fin 3)).ι))
    have hmem : (SSet.yonedaEquiv e).val ∈ (horn 2 (0 : Fin 3)).obj (op ⦋1⦌) :=
      (SSet.yonedaEquiv e).property
    have hle : g 0 ≤ g 1 := g.monotone (by decide : (0 : Fin 2) ≤ 1)
    have hEqDeg (i : Fin 3) (hi0 : g 0 = i) (hi1 : g 1 = i) :
        IsCartesianEdge (arrowEndpoint X 1) (e ≫ p) := by
      have hdeg : e = stdSimplex.isTerminalObj₀.from Interval ≫
          SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro j
        change g j = (stdSimplex.asOrderHom (SSet.yonedaEquiv
          (stdSimplex.isTerminalObj₀.from Interval ≫
            SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫ (horn 2 0).ι))) j
        have hval : stdSimplex.isTerminalObj₀.from Interval ≫
            SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫ (horn 2 0).ι =
            stdSimplex.isTerminalObj₀.from Interval ≫
              SSet.const ((e ≫ (horn 2 0).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
          rw [SSet.const_comp]; rfl
        rw [hval]
        have hr : (stdSimplex.asOrderHom (SSet.yonedaEquiv
            (stdSimplex.isTerminalObj₀.from Interval ≫
              SSet.const ((e ≫ (horn 2 0).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))) j = g 0 := by
          have h1 : SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Interval ≫
              SSet.const ((e ≫ (horn 2 0).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
              (Δ[2]).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
                ((e ≫ (horn 2 0).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
            rw [SSet.yonedaEquiv_comp]; rfl
          rw [h1]
          have h2 : (e ≫ (horn 2 0).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              (Δ[2]).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
                (SSet.yonedaEquiv (e ≫ (horn 2 0).ι)) := by
            have hn := ConcreteCategory.congr_hom
              ((e ≫ (horn 2 0).ι).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
              (SSet.yonedaEquiv (𝟙 Interval))
            exact hn
          rw [h2]; rfl
        rw [hr]
        fin_cases j
        · rfl
        · exact hi1.trans hi0.symm
      rw [hdeg, Category.assoc]
      exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
    generalize hg0 : g 0 = i0
    generalize hg1 : g 1 = i1
    fin_cases i0 <;> fin_cases i1
    · exact hEqDeg 0 hg0 hg1
    · have he : e = horn₂₀.ι₀₁ := by
        apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
        fin_cases j
        · exact hg0
        · exact hg1
      rwa [he]
    · have he : e = horn₂₀.ι₀₂ := by
        apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
        fin_cases j
        · exact hg0
        · exact hg1
      rwa [he]
    · rw [hg0, hg1] at hle; exact absurd hle (by decide)
    · exact hEqDeg 1 hg0 hg1
    · -- `g 0 = 1, g 1 = 2` is the missing face `0` of `Λ[2, 0]`, impossible!
      exfalso
      rw [SSet.mem_horn_iff_notMem_range] at hmem
      obtain ⟨k, hk, hnot⟩ := hmem
      have hk' : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
      rcases hk' with rfl | rfl
      · exact hnot ⟨0, hg0⟩
      · exact hnot ⟨1, hg1⟩
    · rw [hg0, hg1] at hle; exact absurd hle (by decide)
    · rw [hg0, hg1] at hle; exact absurd hle (by decide)
    · exact hEqDeg 2 hg0 hg1

/-- The cone point of `Λ[2, 0]▷` maps to the corner `(1, 1)` under `horn20RightConeIsoSquare`. -/
private theorem horn20RightConeIsoSquare_point :
    (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      squareCorner 1 1 := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app horn20RightConeIsoSquare_hom_inr.{u} (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  apply (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1
  exact h

/-- Pushout descent `(1)` is equivalent to `HasTruncatedDescentOfShape k Λ[2, 0] X`. -/
theorem hasTruncatedPushoutDescent_iff_horn20 {X : SSet.{u}} [X.Quasicategory]
    (hPush : AdmitsPushouts X) (hUniv : HasUniversalColimitsOfShape (Λ[2, 0] : SSet.{u}) X)
    {k : ℤ} (hk : -2 ≤ k) :
    HasTruncatedPushoutDescent k X ↔ HasTruncatedDescentOfShape k (Λ[2, 0] : SSet.{u}) X := by
  have hp := hUniv.1
  have hExist : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X, ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admits hPush
  have hCorner00 : (horn₂₀.ι₀₁.{u} ≫ DisjointCoproductPullback.squareBase).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = squareCorner 0 0 := by
    rw [DisjointCoproductPullback.squareBase_first]; rfl
  have hCorner10 : (horn₂₀.ι₀₁.{u} ≫ DisjointCoproductPullback.squareBase).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = squareCorner 1 0 := by
    rw [DisjointCoproductPullback.squareBase_first]; rfl
  have hCorner01 : (horn₂₀.ι₀₂.{u} ≫ DisjointCoproductPullback.squareBase).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = squareCorner 0 1 := by
    rw [DisjointCoproductPullback.squareBase_second]; rfl
  constructor
  · intro hPD α h₀ h₁ hCart hTrunc
    let s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ Ar X := horn20RightConeIsoSquare.inv ≫ α
    have hsα : horn20RightConeIsoSquare.hom ≫ s = α := by
      dsimp only [s]; rw [Iso.hom_inv_id_assoc]
    have hPo : IsPushoutSquare s := by
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ s)
      rw [hsα]
      exact (isColimitDiagram_arrow_iff hPush α).2 ⟨h₀, h₁⟩
    have hCartLegs := (isCartesianTransformation_horn20_iff hp _).1 hCart
    have hT : IsCartesianEdge (arrowEndpoint X 1) (squareTop ≫ s) := by
      have hEq : squareTop ≫ s = horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ α := by
        rw [squareTop_eq_upperSide, ← DisjointCoproductPullback.squareBase_first, Category.assoc]
        change horn₂₀.ι₀₁ ≫ (simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom) ≫ s = _
        rw [Category.assoc, hsα]
      rw [hEq]; exact hCartLegs.1
    have hL : IsCartesianEdge (arrowEndpoint X 1) (squareLeft ≫ s) := by
      have hEq : squareLeft ≫ s = horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _ ≫ α := by
        rw [squareLeft_eq_leftSide, ← DisjointCoproductPullback.squareBase_second, Category.assoc]
        change horn₂₀.ι₀₂ ≫ (simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom) ≫ s = _
        rw [Category.assoc, hsα]
      rw [hEq]; exact hCartLegs.2
    have hTr00 : IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (squareCorner 0 0))) := by
      rw [← hCorner00]
      change IsTruncatedMorphism k (arrowVertexEdge
        (((horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom) ≫ s).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      rw [Category.assoc, Category.assoc, hsα]
      exact hTrunc ((horn₂₀.ι₀₁.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hTr10 : IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (squareCorner 1 0))) := by
      rw [← hCorner10]
      change IsTruncatedMorphism k (arrowVertexEdge
        (((horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom) ≫ s).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
      rw [Category.assoc, Category.assoc, hsα]
      exact hTrunc ((horn₂₀.ι₀₁.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    have hTr01 : IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (squareCorner 0 1))) := by
      rw [← hCorner01]
      change IsTruncatedMorphism k (arrowVertexEdge
        (((horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom) ≫ s).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
      rw [Category.assoc, Category.assoc, hsα]
      exact hTrunc ((horn₂₀.ι₀₂.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    obtain ⟨hR, hB⟩ := hPD s hPo hT hL hTr00 hTr10 hTr01
    have hCartS : IsCartesianTransformation s :=
      (isCartesianTransformation_square_iff hp s).2 ⟨hT, hL, hR, hB⟩
    have hCartα : IsCartesianTransformation α := by
      rw [← hsα]
      exact fun e ↦ hCartS (e ≫ horn20RightConeIsoSquare.hom)
    exact ⟨hCartα,
      isTruncatedMorphism_apex_of_isCartesianTransformation hExist hUniv hk α hCartα h₁ hTrunc⟩
  · intro hDesc s hs hT hL h00 h10 h01
    let α := horn20RightConeIsoSquare.hom ≫ s
    have hpt := (isColimitDiagram_arrow_iff hPush α).1 hs
    have hCartBase : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ α) := by
      refine (isCartesianTransformation_horn20_iff hp _).2 ⟨?_, ?_⟩
      · change IsCartesianEdge _ (horn₂₀.ι₀₁ ≫ DisjointCoproductPullback.squareBase ≫ s)
        rw [← Category.assoc, DisjointCoproductPullback.squareBase_first]
        exact hT
      · change IsCartesianEdge _ (horn₂₀.ι₀₂ ≫ DisjointCoproductPullback.squareBase ≫ s)
        rw [← Category.assoc, DisjointCoproductPullback.squareBase_second]
        exact hL
    have hTrBase : ∀ x : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
        IsTruncatedMorphism k (arrowVertexEdge ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) x)) := by
      intro x
      change IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌)
        ((DisjointCoproductPullback.squareBase.{u}).app (op ⦋0⦌) x)))
      rcases horn20_vertex_image x with h | h | h <;> rw [h]
      · exact h00
      · exact h10
      · exact h01
    have hCartα := (hDesc α hpt.1 hpt.2 hCartBase hTrBase).1
    have hCartS : IsCartesianTransformation s := by
      intro e
      have h := hCartα (e ≫ horn20RightConeIsoSquare.inv)
      rwa [Category.assoc, show horn20RightConeIsoSquare.inv ≫ α = s by
        dsimp only [α]; rw [Iso.inv_hom_id_assoc]] at h
    have hSides := (isCartesianTransformation_square_iff hp s).1 hCartS
    exact ⟨hSides.2.2.1, hSides.2.2.2⟩

/-- Helper: every `FunctorToTypes.Small.{w}` instance for finite shapes. -/
private theorem small_finite {K : SSet.{u}} [K.Finite] : FunctorToTypes.Small.{w} K := by
  intro d
  have : Finite (K.obj d) := by
    have : Finite (K _⦋d.unop.len⦌) := inferInstance
    exact this
  infer_instance

/-- Helper: every initial simplicial set is `w`-small. -/
private theorem small_initial {K : SSet.{u}} (hK : Limits.IsInitial K) :
    FunctorToTypes.Small.{w} K := by
  intro d
  let e := hK.uniqueUpToIso (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u})))
  have : IsEmpty (K.obj d) := ⟨fun x ↦ (e.hom.app d x).property⟩
  infer_instance

/-- Helper: `FunctorToTypes.Small.{w}` for `nerve (Discrete I)` when `Small.{w} I`. -/
private theorem small_discreteNerve {I : Type u} [Small.{w} I] :
    FunctorToTypes.Small.{w} (nerve (Discrete I)) := by
  intro d
  exact small_of_injective
    (f := fun s : (nerve (Discrete I)).obj d ↦ (s.obj 0).as)
    (fun s t h ↦ by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hs : (s.obj 0).as = (s.obj i).as :=
        Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i)))
      have ht : (t.obj 0).as = (t.obj i).as :=
        Discrete.eq_of_hom (t.map (homOfLE (Fin.zero_le i)))
      exact Discrete.ext (hs.symm.trans (h.trans ht)))

/-- **HTT Theorem 6.4.4.5: `(1) ↔ (2)`.** Under universal small colimits and disjoint coproducts,
pushout descent for `k`-truncated morphisms (`-2 ≤ k`) is equivalent to localness of the class of
`k`-truncated morphisms (HTT Definition 6.1.3.8 / Lemma 6.1.3.7(3)). -/
theorem hasTruncatedPushoutDescent_iff_isLocalArrowClass {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    {k : ℤ} (hk : -2 ≤ k) :
    HasTruncatedPushoutDescent k X ↔
      IsLocalArrowClass.{u, w} (truncatedMorphismClass k X) := by
  have : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_finite
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have hPush : AdmitsPushouts X := fun d ↦ hColim d
  have hInit : HasInitialObject X := by
    obtain ⟨c, _, hc⟩ := hColim (K := ⊥_ SSet.{u}) (initial.to X)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u})) c).1 hc⟩
  constructor
  · intro hPD
    refine ⟨isPullbackStableArrowClass_truncatedMorphismClass k X, ?_, ?_⟩
    · intro I _ q h₀ h₁ hS
      have : FunctorToTypes.Small.{w} (nerve (Discrete I)) := small_discreteNerve
      rw [mem_truncatedMorphismClass_arrowVertexEquiv_iff]
      exact TruncatedCoproductMorphisms.isTruncatedMorphism_coproduct
        (exists_isInfinityColimit_of_admits (fun d ↦ hColim d)) hInit hPush
        (hUniv (⊥_ SSet.{u})) (hUniv (nerve (Discrete I))) hDis hk q h₀ h₁
        (fun i ↦ (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1 (hS i))
    · intro s hs hT hL h00 h10 h01
      have h00' := (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1 h00
      have h10' := (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1 h10
      have h01' := (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1 h01
      obtain ⟨hR, hB⟩ := hPD s hs hT hL h00' h10' h01'
      refine ⟨hR, hB, ?_⟩
      rw [mem_truncatedMorphismClass_arrowVertexEquiv_iff]
      have hDesc := (hasTruncatedPushoutDescent_iff_horn20 hPush (hUniv Λ[2, 0]) hk).1 hPD
      let α := horn20RightConeIsoSquare.hom ≫ s
      have hpt := (isColimitDiagram_arrow_iff hPush α).1 hs
      have hCartBase : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ α) := by
        refine (isCartesianTransformation_horn20_iff (hUniv Λ[2, 0]).1 _).2 ⟨?_, ?_⟩
        · change IsCartesianEdge _ (horn₂₀.ι₀₁ ≫ DisjointCoproductPullback.squareBase ≫ s)
          rw [← Category.assoc, DisjointCoproductPullback.squareBase_first]; exact hT
        · change IsCartesianEdge _ (horn₂₀.ι₀₂ ≫ DisjointCoproductPullback.squareBase ≫ s)
          rw [← Category.assoc, DisjointCoproductPullback.squareBase_second]; exact hL
      have hTrBase : ∀ x : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
          IsTruncatedMorphism k (arrowVertexEdge ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) x)) := by
        intro x
        change IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌)
          ((DisjointCoproductPullback.squareBase.{u}).app (op ⦋0⦌) x)))
        rcases horn20_vertex_image x with h | h | h <;> rw [h]
        · exact h00'
        · exact h10'
        · exact h01'
      have hApex := (hDesc α hpt.1 hpt.2 hCartBase hTrBase).2
      have hApexEq : SSet.yonedaEquiv (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) ≫ α) =
          s.app (op ⦋0⦌) (squareCorner 1 1) := by
        dsimp only [α]
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        have hpt : SSet.yonedaEquiv (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) ≫
            horn20RightConeIsoSquare.hom) = squareCorner 1 1 :=
          (congrArg ((simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) ≫
            horn20RightConeIsoSquare.hom).app (op ⦋0⦌))
              (show SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 from
                stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))).trans
            horn20RightConeIsoSquare_point
        exact congrArg (s.app (op ⦋0⦌)) hpt
      rwa [hApexEq] at hApex
  · rintro ⟨-, -, hPD⟩ s hs hT hL h00 h10 h01
    obtain ⟨hR, hB, -⟩ := hPD s hs hT hL
      ((mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 h00)
      ((mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 h10)
      ((mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 h01)
    exact ⟨hR, hB⟩

/-! #### Invariance under shape isomorphism and base shapes -/

/-- Fixed-shape descent is invariant under isomorphism of diagram shapes. -/
private theorem hasTruncatedDescentOfShape_of_iso {K K' X : SSet.{u}} [X.Quasicategory] {k : ℤ}
    (e : K' ≅ K) (h : HasTruncatedDescentOfShape k K' X) :
    HasTruncatedDescentOfShape k K X := by
  intro α h₀ h₁ hCart hTrunc
  let α' := simplicialRightConeFunctor.map e.hom ≫ α
  have h₀' : IsColimitDiagram (α' ≫ arrowEndpoint X 0) := by
    rw [Category.assoc]
    exact (HigherToposTheory.isColimitDiagram_iff_of_iso e (α ≫ arrowEndpoint X 0)).1 h₀
  have h₁' : IsColimitDiagram (α' ≫ arrowEndpoint X 1) := by
    rw [Category.assoc]
    exact (HigherToposTheory.isColimitDiagram_iff_of_iso e (α ≫ arrowEndpoint X 1)).1 h₁
  have hBaseEq : simplicialRightConeDiagram.app K' ≫ α' =
      e.hom ≫ simplicialRightConeDiagram.app K ≫ α := by
    dsimp only [α']
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ α) (simplicialRightConeDiagram.naturality e.hom).symm
  have hCart' : IsCartesianTransformation (simplicialRightConeDiagram.app K' ≫ α') := by
    rw [hBaseEq]
    exact fun u ↦ hCart (u ≫ e.hom)
  have hTrunc' : ∀ x : K' _⦋0⦌, IsTruncatedMorphism k
      (arrowVertexEdge ((simplicialRightConeDiagram.app K' ≫ α').app (op ⦋0⦌) x)) := by
    intro x
    rw [hBaseEq]
    exact hTrunc (e.hom.app (op ⦋0⦌) x)
  obtain ⟨hC', hA'⟩ := h α' h₀' h₁' hCart' hTrunc'
  refine ⟨fun u ↦ ?_, ?_⟩
  · have hEq : u ≫ α = (u ≫ simplicialRightConeFunctor.map e.inv) ≫ α' := by
      dsimp only [α']
      rw [Category.assoc, ← Category.assoc (simplicialRightConeFunctor.map e.inv),
        ← simplicialRightConeFunctor.map_comp, e.inv_hom_id, simplicialRightConeFunctor.map_id,
        Category.id_comp]
    rw [hEq]
    exact hC' _
  · have hPtEq : simplicialRightConePoint.app K' ≫ α' = simplicialRightConePoint.app K ≫ α := by
      dsimp only [α']
      rw [← Category.assoc]
      have hnat := simplicialRightConePoint.naturality e.hom
      change 𝟙 (Δ[0] : SSet.{u}) ≫ simplicialRightConePoint.app K =
        simplicialRightConePoint.app K' ≫ simplicialRightConeFunctor.map e.hom at hnat
      rw [Category.id_comp] at hnat
      exact congrArg (· ≫ α) hnat.symm
    rwa [← hPtEq]

/-- Base shape 1: descent holds unconditionally for any initial simplicial set `K`. -/
private theorem hasTruncatedDescentOfShape_of_isInitial {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (hK : Limits.IsInitial K) {k : ℤ} (hk : -2 ≤ k) :
    HasTruncatedDescentOfShape k K X := by
  intro α h₀ h₁ hCart _
  have hEmpty (x : K _⦋0⦌) : False := by
    let e := hK.uniqueUpToIso (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u})))
    exact (e.hom.app (op ⦋0⦌) x).property
  refine ⟨isCartesianTransformation_rightCone_of_radial hp α hCart (fun x ↦ (hEmpty x).elim), ?_⟩
  have hIso := isIso_apex_of_isColimitDiagram α h₀ h₁ (fun x ↦ (hEmpty x).elim)
  exact ((isTruncatedMorphism_neg_two_iff_isIso _).2 hIso).mono hk

/-- Base shape 2: descent holds unconditionally for every standard simplex `Δ[m]`. -/
private theorem hasTruncatedDescentOfShape_stdSimplex {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (m : ℕ) {k : ℤ} :
    HasTruncatedDescentOfShape k (Δ[m] : SSet.{u}) X := by
  intro α h₀ h₁ hCart hTrunc
  -- The last vertex `m` of `Δ[m]` is right anodyne, so the edge `m → ∞` is an equivalence in both
  -- source and target, hence Cartesian!
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))
  let lastVert : (Δ[m] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv v
  have hv_const : SSet.const lastVert = v := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hLastEq (i : Fin 2) (hi : IsColimitDiagram (α ≫ arrowEndpoint X i)) :
      IsEquivalenceEdge (rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert ≫ α ≫ arrowEndpoint X i) := by
    let p := simplicialJoinInl (Δ[m] : SSet.{u}) Δ[0] ≫ (α ≫ arrowEndpoint X i)
    have htriv := trivialKanFibrations_simplicialUndercategoryRestrict v
      (isRightAnodyne_stdSimplex_lastVertex m) p
    let c := (simplicialUndercategoryVertexEquiv p).symm ⟨α ≫ arrowEndpoint X i, rfl⟩
    let cV := (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 X) (by simp)).app (op ⦋0⦌) c
    have hcV : IsColimitDiagram (simplicialRightConeFunctor.map v ≫ α ≫ arrowEndpoint X i) := by
      have h1 : IsInfinityColimit (v ≫ p) cV :=
        (isInitial_iff_of_trivialKanFibrations htriv c).1 hi
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_change,
        Category.comp_id] at h1
      dsimp only [c] at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    have hEq : rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert ≫ α ≫ arrowEndpoint X i =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialRightConeFunctor.map v ≫ α ≫ arrowEndpoint X i := by
      rw [rightConeRadialEdge, hv_const, Category.assoc]; rfl
    rw [hEq]
    exact DisjointCoproductPullback.isEquivalenceEdge_of_singleton_colimit _ hcV
  have hRadLast : IsCartesianEdge (arrowEndpoint X 1)
      (rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert ≫ α) := by
    apply (HigherToposTheory.isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _
      (by rw [Category.assoc]; exact hLastEq 1 h₁)).2
    rw [Category.assoc]; exact hLastEq 0 h₀
  have hRad (x : (Δ[m] : SSet.{u}) _⦋0⦌) :
      IsCartesianEdge (arrowEndpoint X 1) (rightConeRadialEdge (Δ[m] : SSet.{u}) x ≫ α) := by
    let ix : Fin (m + 1) := stdSimplex.obj₀Equiv x
    let eHom : ⦋1⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨fun j ↦ if j = 0 then ix else Fin.last m,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact Fin.le_last ix
        · exact absurd hab (by decide)
        · exact le_rfl⟩
    let e : (Δ[1] : SSet.{u}) ⟶ Δ[m] := stdSimplex.map eHom
    let τ : (Δ[2] : SSet.{u}) ⟶ simplicialRightCone (Δ[m] : SSet.{u}) :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (e ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = e ≫ simplicialRightConeDiagram.app (Δ[m] : SSet.{u}) := by
      have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          simplicialJoinInl Interval Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      dsimp only [τ]
      rw [← Category.assoc, hInl, simplicialJoinInl_naturality]
      rfl
    have hτ_face (b : Fin 2) : stdSimplex.δ b.castSucc ≫ τ =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ b ≫ e) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      have hD : stdSimplex.δ b.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ b ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
        have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ b) (𝟙 ⦋0⦌)
        have hnat : simplicialJoinBifunctor.map (stdSimplex.δ b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialJoinStdIso 1 0).hom =
            (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
              (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ b) (𝟙 ⦋0⦌)) := by
          rw [CategoryTheory.Functor.map_id] at hn; exact hn
        rw [hnat, Iso.inv_hom_id_assoc]
        fin_cases b <;> exact congrArg stdSimplex.map (by decide)
      dsimp only [τ]
      rw [← Category.assoc, hD, Category.assoc, ← CategoryTheory.Functor.map_comp,
        CategoryTheory.prod_comp, Category.id_comp]
    have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert := by
      have h0 := hτ_face 0
      have he0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const lastVert := by
        rw [hv_const]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map eHom = _
        rw [← stdSimplex.map_comp]
        exact congrArg stdSimplex.map (by ext j; fin_cases j; rfl)
      change stdSimplex.δ (0 : Fin 2).castSucc ≫ τ = _
      rw [h0, he0]; rfl
    have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = rightConeRadialEdge (Δ[m] : SSet.{u}) x := by
      have h1 := hτ_face 1
      have he1 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const x := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective
        change eHom.toOrderHom ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) = ix
        rfl
      change stdSimplex.δ (1 : Fin 2).castSucc ≫ τ = _
      rw [h1, he1]; rfl
    have hFirst : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ α)) := by
      rw [← Category.assoc, hτ₂, Category.assoc]
      exact (isCartesianTransformation_iff_cartesianEdges _).1 hCart e
    have hLast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ (τ ≫ α)) := by
      rw [← Category.assoc, hτ₀]; exact hRadLast
    have hLong := (hp.isCartesianEdge_first_iff_long (τ ≫ α) hLast).1 hFirst
    rwa [← Category.assoc, hτ₁] at hLong
  refine ⟨isCartesianTransformation_rightCone_of_radial hp α hCart hRad, ?_⟩
  -- Truncatedness at the apex transfers along the equivalence `lastVert → ∞` in `Ar X`!
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let eLast := rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert ≫ α
  have hIsoAr : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv eLast))) := by
    have hIsoOfEdgeEq {C : SSet.{u}} [C.Quasicategory] {x₁ y₁ x₂ y₂ : C _⦋0⦌}
        (E₁ : C.Edge x₁ y₁) (E₂ : C.Edge x₂ y₂) (h : E₁.edge = E₂.edge) :
        IsIso (SSet.HomotopyCategory.homMk E₁) ↔ IsIso (SSet.HomotopyCategory.homMk E₂) := by
      cases E₁ with | mk e₁ hs₁ ht₁ =>
        cases E₂ with | mk e₂ hs₂ ht₂ =>
          cases h; cases hs₁; cases ht₁; cases hs₂; cases ht₂; rfl
    have hMapIso (i : Fin 2) (hi : IsEquivalenceEdge (eLast ≫ arrowEndpoint X i)) :
        IsIso ((mapHomotopyCategory (arrowEndpoint X i)).map
          (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv eLast)))) := by
      change IsIso (SSet.HomotopyCategory.homMk
        ((SSet.Edge.mk' (SSet.yonedaEquiv eLast)).map (arrowEndpoint X i)))
      exact (hIsoOfEdgeEq ((SSet.Edge.mk' (SSet.yonedaEquiv eLast)).map (arrowEndpoint X i))
        (SSet.Edge.mk' (SSet.yonedaEquiv (eLast ≫ arrowEndpoint X i)))
        (SSet.yonedaEquiv_comp eLast (arrowEndpoint X i)).symm).2 hi
    exact SliceClassification.isIso_arrowHom _
      (hMapIso 0 (hLastEq 0 h₀)) (hMapIso 1 (hLastEq 1 h₁))
  obtain ⟨invE, hInvE⟩ := SliceClassification.exists_homMk_eq
    (inv (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv eLast))))
  let invMap : Interval ⟶ Ar X := SSet.yonedaEquiv.symm invE.edge
  have hInvIso : IsIso (SSet.HomotopyCategory.homMk invE) := by
    rw [hInvE]; infer_instance
  have hInvCart : IsCartesianEdge (arrowEndpoint X 1) invMap :=
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) invE).1 hInvIso).1
  have hSrcLast : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eLast) =
      (simplicialRightConeDiagram.app (Δ[m] : SSet.{u}) ≫ α).app (op ⦋0⦌) lastVert := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert =
        SSet.const lastVert ≫ simplicialRightConeDiagram.app (Δ[m] : SSet.{u}) := by
      have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInl Δ[0] Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      rw [rightConeRadialEdge, ← Category.assoc, hInl, simplicialJoinInl_naturality]; rfl
    dsimp only [eLast]
    rw [← Category.assoc, h1, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]; rfl
  have hTgtLast : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eLast) =
      SSet.yonedaEquiv (simplicialRightConePoint.app (Δ[m] : SSet.{u}) ≫ α) := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge (Δ[m] : SSet.{u}) lastVert =
        simplicialRightConePoint.app (Δ[m] : SSet.{u}) := by
      have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInr Δ[0] Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      rw [rightConeRadialEdge, ← Category.assoc, hInr, simplicialJoinInr_naturality,
        Category.id_comp]; rfl
    rw [← Category.assoc, h0]
  have hLimInv : IsLimitDiagram (arrowCoherentSquare invMap) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram invMap).1 hInvCart
  have hInv0 : invMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (simplicialRightConePoint.app (Δ[m] : SSet.{u}) ≫ α) := by
    have hEq := yonedaEquiv_δ_comp_eq_app invMap 1
    rw [show (1 : Fin 2) - 1 = 0 from rfl] at hEq
    rw [← hEq]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm invE.edge) = _
    rw [invE.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, ← hTgtLast,
      ← stdSimplex.yonedaEquiv_δ_comp]
  have hInv1 : invMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (simplicialRightConeDiagram.app (Δ[m] : SSet.{u}) ≫ α).app (op ⦋0⦌) lastVert := by
    have hEq := yonedaEquiv_δ_comp_eq_app invMap 0
    rw [show (1 : Fin 2) - 0 = 1 from rfl] at hEq
    rw [← hEq]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm invE.edge) = _
    rw [invE.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply, ← hSrcLast,
      ← stdSimplex.yonedaEquiv_δ_comp]
  have hRes := hLimInv.isTruncatedMorphism_of_pullback (k := k) (hInv1.symm ▸ hTrunc lastVert)
  rwa [hInv0] at hRes

/-- Base shape 3: descent holds for every `w`-small discrete nerve `nerve (Discrete I)` by
HTT Lemma 6.4.4.4 (`TruncatedCoproductMorphisms`). -/
private theorem hasTruncatedDescentOfShape_discreteNerve {I : Type u} {X : SSet.{u}}
    [X.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ X, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject X) (hPushouts : AdmitsPushouts X)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) X)
    (hDis : HasDisjointCoproducts X) {k : ℤ} (hk : -2 ≤ k) :
    HasTruncatedDescentOfShape k (nerve (Discrete I)) X := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · have hInitK : Limits.IsInitial (nerve (Discrete I)) :=
      Limits.IsInitial.ofUniqueHom
        (fun _ ↦ { app := fun _ ↦ TypeCat.ofHom fun x ↦ hEmpty.elim (x.obj 0).as
                   naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
                     hEmpty.elim (x.obj 0).as })
        (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          hEmpty.elim (x.obj 0).as)
    exact hasTruncatedDescentOfShape_of_isInitial hUniv.1 hInitK hk
  · obtain ⟨i₀⟩ := hNonempty
    intro α h₀ h₁ _ hTrunc
    have hCartSummand (i : I) : IsCartesianEdge (arrowEndpoint X 1) (summand α i) :=
      TruncatedCoproductMorphisms.isCartesian_summand hExist hInitial hPushouts
        hUnivInitial hUniv hDis α h₀ h₁ i
    have hCartα : IsCartesianTransformation α :=
      TruncatedCoproductMorphisms.cartesianTransformation_of_summands hUniv.1 α i₀ hCartSummand
    have hApex : IsTruncatedMorphism k (arrowVertexEdge (apexVertex α)) :=
      TruncatedCoproductMorphisms.isTruncatedMorphism_coproduct hExist hInitial hPushouts
        hUnivInitial hUniv hDis hk α h₀ h₁ fun i ↦ by
          rw [TruncatedCoproductMorphisms.summandVertex_eq]
          exact hTrunc _
    exact ⟨hCartα, hApex⟩

/-! #### Lemma B: Cartesian cone comparison along `A ⋆ Δ[1]` -/

/-- The canonical isomorphism `(A ⋆ Δ[0]) ⋆ Δ[0] ≅ A ⋆ Δ[1]`. -/
private def doubleConeIsoJoinInterval (A : SSet.{u}) :
    simplicialJoin (simplicialRightCone A) (Δ[0] : SSet.{u}) ≅ simplicialJoin A Interval :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator A Δ[0] Δ[0] ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl A).prod (simplicialJoinStdIso 0 0))

set_option maxHeartbeats 600000 in
/-- **Lemma B (Cartesian cone comparison).** Let `θ : A ⋆ Δ[1] → Fun(Δ¹, X)` be a transformation
such that `θ|_{A ⋆ {0}}` is a colimit diagram at both endpoints `0` and `1`, and `θ|_{A ⋆ {1}}`
is a Cartesian transformation. Under `HasUniversalColimitsOfShape A X` (with colimits of shape
`A`), the edge `θ|_{{0} → {1}}` between the two cone points is a Cartesian edge of
`arrowEndpoint X 1`. -/
private theorem isCartesianEdge_of_joinInterval_colimit_cartesian {A X : SSet.{u}}
    [X.Quasicategory]
    (hColim : ∀ d : A ⟶ X, ∃ q : simplicialRightCone A ⟶ X,
      simplicialRightConeDiagram.app A ≫ q = d ∧ IsColimitDiagram q)
    (hUniv : HasUniversalColimitsOfShape A X)
    (θ : simplicialJoin A Interval ⟶ Ar X)
    (h₀₀ : IsColimitDiagram
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ θ ≫ arrowEndpoint X 0))
    (h₀₁ : IsColimitDiagram
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ θ ≫ arrowEndpoint X 1))
    (h₁Cart : IsCartesianTransformation
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ θ)) :
    IsCartesianEdge (arrowEndpoint X 1) (simplicialJoinInr A Interval ≫ θ) := by
  let hp := hUniv.1
  let e := doubleConeIsoJoinInterval A
  let θ' : simplicialJoin (simplicialRightCone A) (Δ[0] : SSet.{u}) ⟶ Ar X := e.hom ≫ θ
  let iA : A ⟶ simplicialRightCone A := simplicialRightConeDiagram.app A
  have : Mono iA := LeanFormalizations.Quasicategories.mono_inl A (Δ[0] : SSet.{u})
  -- Identify the `A ⋆ {1}` face of `θ'` with `θ|_{A ⋆ {1}}`.
  have hFace1 : simplicialJoinBifunctor.map (iA ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ e.hom =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) := by
    dsimp only [e, doubleConeIsoJoinInterval, iA, simplicialRightConeDiagram]
    rw [Iso.trans_hom, ← Category.assoc]
    have hInl : simplicialJoinBifunctor.map (simplicialJoinInl A (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator A (Δ[0] : SSet.{u}) Δ[0]).hom =
        simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator A Δ[0] Δ[0]
    rw [hInl]
    change simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 A ×ₘ (simplicialJoinStdIso 0 0).hom) = _
    rw [← simplicialJoinBifunctor.map_comp, CategoryTheory.prod_comp, Category.id_comp]
    congr 2
    rw [simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by decide :
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2))
  -- Extend `θ|_{A ⋆ {1}}` to a Cartesian transformation `β'` on `(A ⋆ Δ[0]) ⋆ Δ[0]` with the same
  -- target `θ' ≫ arrowEndpoint X 1`.
  obtain ⟨β', hβ'Cart, hβ'Tgt, hβ'Face1⟩ :=
    exists_isCartesianTransformation_extend hp iA (θ' ≫ arrowEndpoint X 1) h₁Cart
      (by rw [← Category.assoc, ← Category.assoc, hFace1])
  let β : simplicialJoin A Interval ⟶ Ar X := e.inv ≫ β'
  have hβCart : IsCartesianTransformation β := fun u ↦ hβ'Cart (u ≫ e.inv)
  have hβTgt : β ≫ arrowEndpoint X 1 = θ ≫ arrowEndpoint X 1 := by
    dsimp only [β]
    rw [Category.assoc, hβ'Tgt]
    dsimp only [θ']
    rw [← Category.assoc, Iso.inv_hom_id_assoc]
  have hβFace1 : simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ β =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ θ := by
    dsimp only [β]
    conv_lhs => rw [← hFace1, Category.assoc, Iso.hom_inv_id_assoc]
    exact hβ'Face1
  -- Compare `θ` and `β` as edges in the undercategory `(Ar X)_{p/}` where `p = θ|_A`.
  let p : A ⟶ Ar X := simplicialJoinInl A Interval ≫ θ
  have hβBase : simplicialJoinInl A Interval ≫ β = p := by
    have hInl0 : simplicialJoinInl A Interval =
        simplicialJoinInl A (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [simplicialJoinInl_naturality, Category.id_comp]
    rw [hInl0, Category.assoc, hβFace1, ← Category.assoc, ← hInl0]
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let uθ := (simplicialUndercategoryHomEquiv p Interval).symm ⟨θ, rfl⟩
  let uβ := (simplicialUndercategoryHomEquiv p Interval).symm ⟨β, hβBase⟩
  let vθ₀ := (simplicialUndercategoryVertexEquiv p).symm
    ⟨simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ θ, by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]⟩
  let vβ₀ := (simplicialUndercategoryVertexEquiv p).symm
    ⟨simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ β, by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hβBase]⟩
  let v₁ := (simplicialUndercategoryVertexEquiv p).symm
    ⟨simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ θ, by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]⟩
  have hFaceU (f : simplicialJoin A Interval ⟶ Ar X) (hf : simplicialJoinInl A Interval ≫ f = p)
      (b : Fin 2) (r : simplicialRightCone A ⟶ Ar X)
      (hr : simplicialJoinInl A Δ[0] ≫ r = p)
      (hfr : simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ b) ≫ f = r) :
      (simplicialUndercategory p).δ b
        (SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Interval).symm ⟨f, hf⟩)) =
        (simplicialUndercategoryVertexEquiv p).symm ⟨r, hr⟩ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hfr
  let Eθ : (simplicialUndercategory p).Edge vθ₀ v₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv uθ)
      (hFaceU θ rfl 1 _ _ rfl) (hFaceU θ rfl 0 _ _ rfl)
  let Eβ : (simplicialUndercategory p).Edge vβ₀ v₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv uβ)
      (hFaceU β hβBase 1 _ _ rfl) (hFaceU β hβBase 0 _ _ hβFace1)
  have hvθ₀ : IsInfinityColimit p vθ₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact (isColimitDiagram_arrow_iff hColim _).2 ⟨h₀₀, h₀₁⟩
  have hvβ₀ : IsInfinityColimit p vβ₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    have hβ₀Cart : IsCartesianTransformation
        (simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ β) :=
      fun u ↦ by
        rw [← Category.assoc]
        exact hβCart (u ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)))
    have hβ₀₁ : IsColimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ β) ≫ arrowEndpoint X 1) := by
      rw [Category.assoc, hβTgt]; exact h₀₁
    have hβ₀₀ : IsColimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ β) ≫ arrowEndpoint X 0) :=
      (hasUniversalColimitsOfShape_iff_cartesianTransformation hp
        (exists_isInfinityColimit_of_admits hColim)).1 hUniv _ hβ₀Cart hβ₀₁
    exact (isColimitDiagram_arrow_iff hColim _).2 ⟨hβ₀₀, hβ₀₁⟩
  obtain ⟨hIθ⟩ := (IsInfinityColimit.isHInitial hvθ₀).isInitial_homotopyCategory
  obtain ⟨hIβ⟩ := (IsInfinityColimit.isHInitial hvβ₀).isInitial_homotopyCategory
  let iso : SSet.HomotopyCategory.mk vθ₀ ≅ SSet.HomotopyCategory.mk vβ₀ :=
    hIθ.uniqueUpToIso hIβ
  have hTri : SSet.HomotopyCategory.homMk Eθ = iso.hom ≫ SSet.HomotopyCategory.homMk Eβ :=
    hIθ.hom_ext _ _
  let π := simplicialUndercategoryProjection p
  have hProj : SSet.HomotopyCategory.homMk (Eθ.map π) =
      (mapHomotopyCategory π).map iso.hom ≫ SSet.HomotopyCategory.homMk (Eβ.map π) := by
    have h := congrArg (mapHomotopyCategory π).map hTri
    rw [Functor.map_comp] at h
    exact h
  have hEdgeEq (f : simplicialJoin A Interval ⟶ Ar X) (hf : simplicialJoinInl A Interval ≫ f = p)
      {a b : (simplicialUndercategory p) _⦋0⦌}
      (E : (simplicialUndercategory p).Edge a b)
      (hE : E.edge = SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Interval).symm ⟨f, hf⟩)) :
      SSet.yonedaEquiv.symm (E.map π).edge = simplicialJoinInr A Interval ≫ f := by
    rw [SSet.Edge.map_edge, hE, ← SSet.yonedaEquiv_symm_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.symm_apply_apply]
    exact congrArg (simplicialJoinInr A Interval ≫ ·)
      (congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv p Interval) ⟨f, hf⟩))
  have hEθ : SSet.yonedaEquiv.symm (Eθ.map π).edge = simplicialJoinInr A Interval ≫ θ :=
    hEdgeEq θ rfl Eθ rfl
  have hEβ : SSet.yonedaEquiv.symm (Eβ.map π).edge = simplicialJoinInr A Interval ≫ β :=
    hEdgeEq β hβBase Eβ rfl
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  rw [← hEθ, ← SliceClassification.isCartesianHom_homMk_iff, hProj]
  have hβEdge : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
      (SSet.HomotopyCategory.homMk (Eβ.map π)) := by
    rw [SliceClassification.isCartesianHom_homMk_iff, hEβ]
    exact (isCartesianTransformation_iff_cartesianEdges β).1 hβCart (simplicialJoinInr A Interval)
  rw [hβEdge.comp_iff]
  exact SliceClassification.isCartesianHom_of_isIso inferInstance

/-! #### Master Decomposition Transfer Lemma -/

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
private theorem concreteJoinMapRight_δ_zero_cellMap {K : SSet.{u}} {I : Type u} [SmallCategory I]
    (F : I ⥤ Over K) (σ : ComposableArrows I 1) :
    simplicialJoinBifunctor.map (𝟙 (F.obj (σ.obj 0)).left ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        concreteJoinComparison (F.obj (σ.obj 0)).left Interval ≫ cellMap F σ =
      simplicialRightConeFunctor.map (F.map (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))).left ≫
        coneMap F (σ.obj 1) := by
  have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Interval) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    congrArg stdSimplex.map (by decide)
  rw [hδ]
  exact HigherToposTheory.CoequalizerColimitDecomposition.cellMap_vertex F σ (1 : Fin 2)

open DiagramDecomposition in
private theorem concreteJoinMapRight_δ_one_cellMap {K : SSet.{u}} {I : Type u} [SmallCategory I]
    (F : I ⥤ Over K) (σ : ComposableArrows I 1) :
    simplicialJoinBifunctor.map (𝟙 (F.obj (σ.obj 0)).left ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        concreteJoinComparison (F.obj (σ.obj 0)).left Interval ≫ cellMap F σ =
      coneMap F (σ.obj 0) := by
  have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Interval) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    congrArg stdSimplex.map (by decide)
  rw [← Category.assoc, concreteJoinComparison_naturality, Category.assoc, hδ,
    concreteJoinMapRight_vertexZero_cellMap F σ, concreteJoinComparison_cellMap F (σ.obj 0)]

open DiagramDecomposition in
private theorem simplicialJoinInr_cellMap {K : SSet.{u}} {I : Type u} [SmallCategory I]
    (F : I ⥤ Over K) (σ : ComposableArrows I 1) :
    simplicialJoinInr (F.obj (σ.obj 0)).left Interval ≫
        concreteJoinComparison (F.obj (σ.obj 0)).left Interval ≫ cellMap F σ =
      SSet.yonedaEquiv.symm σ ≫ nerveInclusion F := by
  rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison]
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro y
  change _ = (nerveInclusion F).app (op m) ((SSet.yonedaEquiv.symm σ).app (op m) y)
  rfl

/-- **Master Decomposition Transfer Lemma.** If `F : I ⥤ Over K` is a diagram decomposition whose
nerve inclusion is right anodyne and whose stages cover all vertices of `K`, and if descent holds
for every stage `(F.obj i).left` and for the indexing nerve `nerve I` (with stage colimits and
universal stage colimits), then descent holds for `K`. -/
private theorem hasTruncatedDescentOfShape_of_decomposition
    {K X : SSet.{u}} [X.Quasicategory] {I : Type u} [SmallCategory I]
    (F : I ⥤ Over K)
    (hn : IsRightAnodyne (DiagramDecomposition.nerveInclusion F))
    (hCov : ∀ x : K _⦋0⦌, ∃ (i : I) (y : (F.obj i).left _⦋0⦌),
      (F.obj i).hom.app (op ⦋0⦌) y = x)
    (hStageColim : ∀ i (d : (F.obj i).left ⟶ X),
      ∃ q : simplicialRightCone (F.obj i).left ⟶ X,
        simplicialRightConeDiagram.app (F.obj i).left ≫ q = d ∧ IsColimitDiagram q)
    (hStageUniv : ∀ i, HasUniversalColimitsOfShape (F.obj i).left X)
    (_hKColim : ∀ d : K ⟶ X, ∃ q : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    {k : ℤ}
    (hStageDesc : ∀ i, HasTruncatedDescentOfShape k (F.obj i).left X)
    (hNerveDesc : HasTruncatedDescentOfShape k (nerve I) X) :
    HasTruncatedDescentOfShape k K X := by
  intro α h₀ h₁ hCartK hTruncK
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  let p : K ⟶ Ar X := simplicialRightConeDiagram.app K ≫ α
  -- Step 1: Build pointwise colimit cones `stage i` on each stage `(F.obj i).left`.
  have hStages (i : I) :=
    exists_colimitDiagram_arrow (hStageColim i) ((F.obj i).hom ≫ p)
  choose stage hStageBase hStageCol hStage0 hStage1 using hStages
  have hStageRes (i : I) :
      IsCartesianTransformation (stage i) ∧
        IsTruncatedMorphism k (arrowVertexEdge
          (SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj i).left ≫ stage i))) := by
    refine hStageDesc i (stage i) (hStage0 i) (hStage1 i) ?_ ?_
    · rw [hStageBase i]
      exact fun u ↦ hCartK (u ≫ (F.obj i).hom)
    · intro y
      rw [hStageBase i]
      exact hTruncK ((F.obj i).hom.app (op ⦋0⦌) y)
  -- Step 2: Extend `p` and `stage` to `q : decompositionSSet F ⟶ Ar X`.
  obtain ⟨q, hPrefix, hConeMap⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p stage hStageBase hStageCol
  have hqStage (i : I) : IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ q) :=
    hConeMap i ▸ hStageCol i
  have hqStage0 (i : I) :
      IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ (q ≫ arrowEndpoint X 0)) := by
    rw [← Category.assoc, hConeMap i]; exact hStage0 i
  have hqStage1 (i : I) :
      IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ (q ≫ arrowEndpoint X 1)) := by
    rw [← Category.assoc, hConeMap i]; exact hStage1 i
  -- Step 3: Show `nerveInclusion F ≫ q` is Cartesian (by Lemma B) and vertexwise `k`-truncated.
  have hNerveCart : IsCartesianTransformation (DiagramDecomposition.nerveInclusion F ≫ q) := by
    refine (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ ?_
    let σ : ComposableArrows I 1 := SSet.yonedaEquiv e
    have he : e = SSet.yonedaEquiv.symm σ := (Equiv.symm_apply_apply _ _).symm
    let θ : simplicialJoin (F.obj (σ.obj 0)).left Interval ⟶ Ar X :=
      DiagramDecomposition.concreteJoinComparison (F.obj (σ.obj 0)).left Interval ≫
        DiagramDecomposition.cellMap F σ ≫ q
    have hθInr : simplicialJoinInr (F.obj (σ.obj 0)).left Interval ≫ θ =
        e ≫ DiagramDecomposition.nerveInclusion F ≫ q := by
      dsimp only [θ]
      rw [he, ← Category.assoc, ← Category.assoc,
        Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_cellMap F σ, Category.assoc]
    rw [← hθInr]
    apply isCartesianEdge_of_joinInterval_colimit_cartesian (hStageColim (σ.obj 0))
      (hStageUniv (σ.obj 0)) θ
    · have hEq : simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ θ =
          stage (σ.obj 0) := by
        dsimp only [θ]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinBifunctor.map _),
          concreteJoinMapRight_δ_one_cellMap F σ, hConeMap]
      rw [← Category.assoc, hEq]; exact hStage0 (σ.obj 0)
    · have hEq : simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ θ =
          stage (σ.obj 0) := by
        dsimp only [θ]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinBifunctor.map _),
          concreteJoinMapRight_δ_one_cellMap F σ, hConeMap]
      rw [← Category.assoc, hEq]; exact hStage1 (σ.obj 0)
    · have hEq : simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ θ =
          simplicialRightConeFunctor.map
            (F.map (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))).left ≫ stage (σ.obj 1) := by
        dsimp only [θ]
        rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinBifunctor.map _),
          concreteJoinMapRight_δ_zero_cellMap F σ, Category.assoc, hConeMap]
      rw [hEq]
      exact fun u ↦ (hStageRes (σ.obj 1)).1 (u ≫ simplicialRightConeFunctor.map _)
  have hNerveTrunc (v : (nerve I) _⦋0⦌) :
      IsTruncatedMorphism k (arrowVertexEdge
        ((DiagramDecomposition.nerveInclusion F ≫ q).app (op ⦋0⦌) v)) := by
    let i : I := v.obj 0
    have hv : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v =
        DiagramDecomposition.vertex F i := by
      refine congrArg (DiagramDecomposition.CutFamily.Simplex.mk
        (D := DiagramDecomposition.cutFamily F) (.rightOnly 0) (Nat.zero_add _)) ?_
      exact ComposableArrows.ext₀ rfl
    have hEq : (DiagramDecomposition.nerveInclusion F ≫ q).app (op ⦋0⦌) v =
        SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj i).left ≫ stage i) := by
      change q.app (op ⦋0⦌) ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v) = _
      rw [hv, ← DiagramDecomposition.coneMap_vertex F i, ← hConeMap i, ← Category.assoc,
        SSet.yonedaEquiv_comp]
      rfl
    rw [hEq]
    exact (hStageRes i).2
  -- Step 4: Lift `α : K▷ ⟶ Ar X` to `b : (decompositionSSet F)▷ ⟶ Ar X`.
  obtain ⟨b, hbDiag, hbPref⟩ :=
    DiagramDecomposition.exists_cone_over_prefix F q hqStage α hPrefix
  let e : simplicialRightCone (nerve I) ⟶ Ar X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ b
  have he0 : IsColimitDiagram (e ≫ arrowEndpoint X 0) := by
    have h1 := (DiagramDecomposition.isColimitDiagram_prefix_iff_nerve F (q ≫ arrowEndpoint X 0)
      hqStage0 hn (b ≫ arrowEndpoint X 0) (by rw [← Category.assoc, hbDiag])).1
    rw [← Category.assoc, hbPref] at h1
    simpa only [e, Category.assoc] using h1 h₀
  have he1 : IsColimitDiagram (e ≫ arrowEndpoint X 1) := by
    have h1 := (DiagramDecomposition.isColimitDiagram_prefix_iff_nerve F (q ≫ arrowEndpoint X 1)
      hqStage1 hn (b ≫ arrowEndpoint X 1) (by rw [← Category.assoc, hbDiag])).1
    rw [← Category.assoc, hbPref] at h1
    simpa only [e, Category.assoc] using h1 h₁
  have heBase : simplicialRightConeDiagram.app (nerve I) ≫ e =
      DiagramDecomposition.nerveInclusion F ≫ q := by
    dsimp only [e]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hbDiag]
    rfl
  obtain ⟨heCart, heApex⟩ := hNerveDesc e he0 he1 (heBase.symm ▸ hNerveCart)
    (fun v ↦ heBase.symm ▸ hNerveTrunc v)
  -- Step 5: Every radial edge `x → ∞` of `α` factors through a 2-simplex `x₀ → i → ∞` in `b`.
  have hApexEq : simplicialRightConePoint.app K ≫ α =
      simplicialRightConePoint.app (nerve I) ≫ e := by
    dsimp only [e]
    rw [← hbPref, ← Category.assoc, ← Category.assoc]
    have h1 := simplicialRightConePoint.naturality (DiagramDecomposition.prefixInclusion F)
    have h2 := simplicialRightConePoint.naturality (DiagramDecomposition.nerveInclusion F)
    change 𝟙 _ ≫ simplicialRightConePoint.app _ = _ at h1 h2
    rw [Category.id_comp] at h1 h2
    rw [← h1, ← h2]
  refine ⟨isCartesianTransformation_rightCone_of_radial hp α hCartK fun x ↦ ?_,
    hApexEq.symm ▸ heApex⟩
  obtain ⟨i, y, hy⟩ := hCov x
  let edgeStage : Interval ⟶ DiagramDecomposition.decompositionSSet F :=
    rightConeRadialEdge (F.obj i).left y ≫ DiagramDecomposition.coneMap F i
  let τ : (Δ[2] : SSet.{u}) ⟶ simplicialRightCone (DiagramDecomposition.decompositionSSet F) :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (edgeStage ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ =
      edgeStage ≫ simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F) := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        simplicialJoinInl Interval Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [τ]
    rw [← Category.assoc, hInl, simplicialJoinInl_naturality]; rfl
  have hτ_face (c : Fin 2) : stdSimplex.δ c.castSucc ≫ τ =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.δ c ≫ edgeStage) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    have hD : stdSimplex.δ c.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ c ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ c) (𝟙 ⦋0⦌)
      have hnat : simplicialJoinBifunctor.map (stdSimplex.δ c ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ c) (𝟙 ⦋0⦌)) := by
        rw [CategoryTheory.Functor.map_id] at hn; exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      fin_cases c <;> exact congrArg stdSimplex.map (by decide)
    dsimp only [τ]
    rw [← Category.assoc, hD, Category.assoc, ← CategoryTheory.Functor.map_comp,
      CategoryTheory.prod_comp, Category.id_comp]
  have hEdge0 : stdSimplex.δ (0 : Fin 2) ≫ edgeStage =
      SSet.const (ComposableArrows.mk₀ i) ≫ DiagramDecomposition.nerveInclusion F := by
    have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr Δ[0] Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [edgeStage, rightConeRadialEdge]
    rw [← Category.assoc, ← Category.assoc, hInr, simplicialJoinInr_naturality, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact DiagramDecomposition.coneMap_vertex F i
  have hEdge1 : stdSimplex.δ (1 : Fin 2) ≫ edgeStage =
      SSet.const x ≫ DiagramDecomposition.prefixInclusion F := by
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl Δ[0] Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [edgeStage, rightConeRadialEdge]
    rw [← Category.assoc, ← Category.assoc, hInl, simplicialJoinInl_naturality, Category.assoc]
    change SSet.const y ≫ simplicialRightConeDiagram.app (F.obj i).left ≫
      DiagramDecomposition.coneMap F i = _
    rw [DiagramDecomposition.simplicialRightConeDiagram_coneMap, ← Category.assoc,
      SSet.const_comp, hy]
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ ≫ b =
      rightConeRadialEdge (nerve I) (ComposableArrows.mk₀ i) ≫ e := by
    rw [← Category.assoc]
    have h0 := hτ_face 0
    simp only [Fin.castSucc_zero, hEdge0] at h0
    rw [h0]
    dsimp only [e, rightConeRadialEdge]
    change ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const (ComposableArrows.mk₀ i) ≫
        DiagramDecomposition.nerveInclusion F) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ b =
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const (ComposableArrows.mk₀ i) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        simplicialJoinBifunctor.map (DiagramDecomposition.nerveInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ b
    simp only [Category.assoc]
    rw [← simplicialJoinBifunctor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp]
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ ≫ b = rightConeRadialEdge K x ≫ α := by
    rw [← Category.assoc]
    have h1 := hτ_face 1
    simp only [Fin.castSucc_one, hEdge1] at h1
    rw [h1, ← hbPref]
    dsimp only [rightConeRadialEdge]
    change ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const x ≫
        DiagramDecomposition.prefixInclusion F) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ b =
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        simplicialJoinBifunctor.map (DiagramDecomposition.prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ b
    simp only [Category.assoc]
    rw [← simplicialJoinBifunctor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp]
  have hFirst : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ b)) := by
    rw [← Category.assoc, hτ₂, Category.assoc, hbDiag]
    dsimp only [edgeStage]
    rw [Category.assoc, hConeMap i]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 (hStageRes i).1 _
  have hLast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ (τ ≫ b)) := by
    rw [hτ₀]
    exact (isCartesianTransformation_iff_cartesianEdges e).1 heCart _
  have hLong := (hp.isCartesianEdge_first_iff_long (τ ≫ b) hLast).1 hFirst
  rwa [hτ₁] at hLong

/-! #### Inductive closure to pushouts, finite shapes, coproducts, finite dimensions, and all `w`-small shapes -/

/-- Pushout of shapes preserves `HasTruncatedDescentOfShape`. -/
private theorem hasTruncatedDescentOfShape_of_isPushout
    {L₀ K' L K X : SSet.{u}} [X.Quasicategory]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u]
    (hMidColim : ∀ d : L₀ ⟶ X, ∃ q, simplicialRightConeDiagram.app L₀ ≫ q = d ∧ IsColimitDiagram q)
    (hLeftColim : ∀ d : K' ⟶ X, ∃ q, simplicialRightConeDiagram.app K' ≫ q = d ∧ IsColimitDiagram q)
    (hRightColim : ∀ d : L ⟶ X, ∃ q, simplicialRightConeDiagram.app L ≫ q = d ∧ IsColimitDiagram q)
    (hKColim : ∀ d : K ⟶ X, ∃ q, simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q)
    (hMidUniv : HasUniversalColimitsOfShape L₀ X)
    (hLeftUniv : HasUniversalColimitsOfShape K' X)
    (hRightUniv : HasUniversalColimitsOfShape L X)
    {k : ℤ}
    (hMidDesc : HasTruncatedDescentOfShape k L₀ X)
    (hLeftDesc : HasTruncatedDescentOfShape k K' X)
    (hRightDesc : HasTruncatedDescentOfShape k L X)
    (hHornDesc : HasTruncatedDescentOfShape k (Λ[2, 0] : SSet.{u}) X) :
    HasTruncatedDescentOfShape k K X := by
  refine hasTruncatedDescentOfShape_of_decomposition (spanDiagram h)
    (isRightAnodyne_nerveInclusion_spanDiagram h) ?_ ?_ ?_ hKColim hMidUniv.1 ?_ ?_
  · intro x
    have hpo := h.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    rcases Types.eq_or_eq_of_isPushout hpo x with ⟨z, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨.right, z, rfl⟩
    · exact ⟨.left, y, rfl⟩
  · rintro (_ | _ | _)
    · exact hMidColim
    · exact hLeftColim
    · exact hRightColim
  · rintro (_ | _ | _)
    · exact hMidUniv
    · exact hLeftUniv
    · exact hRightUniv
  · rintro (_ | _ | _)
    · exact hMidDesc
    · exact hLeftDesc
    · exact hRightDesc
  · exact hasTruncatedDescentOfShape_of_iso (nerveSpanIsoHorn20.{u}).symm hHornDesc

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coproduct of shapes `∐ K_a` preserves `HasTruncatedDescentOfShape` (using Proposition 4.4.1.1
and coproduct descent from HTT Lemma 6.4.4.4). -/
private theorem hasTruncatedDescentOfShape_sigma {X : SSet.{u}} [X.Quasicategory]
    {A : Type u} [Small.{w} A] {K : A → SSet.{u}}
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    (hSmallK : ∀ a, FunctorToTypes.Small.{w} (K a))
    {k : ℤ} (hk : -2 ≤ k)
    (hDescK : ∀ a, HasTruncatedDescentOfShape k (K a) X) :
    HasTruncatedDescentOfShape k (∐ K) X := by
  have : ∀ a, FunctorToTypes.Small.{w} (K a) := hSmallK
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_finite
  have : FunctorToTypes.Small.{w} (nerve (Discrete A)) := small_discreteNerve
  have hp := (hUniv (⊥_ SSet.{u})).1
  have hPush : AdmitsPushouts X := fun d ↦ hColim d
  have hInit : HasInitialObject X := by
    obtain ⟨c, _, hc⟩ := hColim (K := ⊥_ SSet.{u}) (initial.to X)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u})) c).1 hc⟩
  have hCopDesc : HasTruncatedDescentOfShape k (nerve (Discrete A)) X :=
    hasTruncatedDescentOfShape_discreteNerve
      (exists_isInfinityColimit_of_admits (fun d ↦ hColim d)) hInit hPush
      (hUniv (⊥_ SSet.{u})) (hUniv (nerve (Discrete A))) hDis hk
  intro α h₀ h₁ hCartBase hTruncBase
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  let P : ∀ a, K a ⟶ Ar X := fun a ↦ Sigma.ι K a ≫ simplicialRightConeDiagram.app (∐ K) ≫ α
  have hStages (a : A) := exists_colimitDiagram_arrow (fun d ↦ hColim d) (P a)
  choose qBar hqBase hqCol hq0 hq1 using hStages
  have hqRes (a : A) :
      IsCartesianTransformation (qBar a) ∧
        IsTruncatedMorphism k (arrowVertexEdge
          (SSet.yonedaEquiv (simplicialRightConePoint.app (K a) ≫ qBar a))) := by
    refine hDescK a (qBar a) (hq0 a) (hq1 a) ?_ ?_
    · rw [hqBase a]
      exact fun u ↦ hCartBase (u ≫ Sigma.ι K a)
    · intro y
      rw [hqBase a]
      exact hTruncBase ((Sigma.ι K a).app (op ⦋0⦌) y)
  have hpDesc : simplicialRightConeDiagram.app (∐ K) ≫ α = Sigma.desc P :=
    Sigma.hom_ext _ _ fun a ↦ by simp [P]
  let inl := Limits.Sigma.map fun a ↦ simplicialJoinInl (K a) (Δ[0] : SSet.{u})
  let pts := (discreteNerveIsoCoproduct A).hom ≫
    Limits.Sigma.map fun a ↦ simplicialJoinInr (K a) (Δ[0] : SSet.{u})
  let cP := (simplicialUndercategoryVertexEquiv (Sigma.desc P)).symm ⟨α, hpDesc⟩
  obtain ⟨cBar, hcBar⟩ := trivialKanFibrations_surjective_zero
    (trivialKanFibrations_coproductColimitLeftMap P qBar hqBase hqCol) cP
  let v := (simplicialUndercategoryVertexEquiv (Sigma.desc qBar) cBar).val
  have hv : simplicialJoinInl _ Δ[0] ≫ v = Sigma.desc qBar :=
    (simplicialUndercategoryVertexEquiv _ cBar).property
  have hφ : joinMapLeft (Y := (Δ[0] : SSet.{u})) inl ≫ v = α := by
    have h : (simplicialUndercategoryVertexEquiv _
        ((coproductColimitLeftMap P qBar hqBase).app (op ⦋0⦌) cBar)).val =
        joinMapLeft (Y := (Δ[0] : SSet.{u})) inl ≫ v := by
      rw [coproductColimitLeftMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id]
      rfl
    rw [hcBar, Equiv.apply_symm_apply] at h
    exact h.symm
  -- Restrict `v` to the discrete nerve of cone points `nerve (Discrete A)`.
  let e : simplicialRightCone (nerve (Discrete A)) ⟶ Ar X :=
    joinMapLeft (Y := (Δ[0] : SSet.{u})) pts ≫ v
  have heCol (t : Fin 2) (ht : IsColimitDiagram (α ≫ arrowEndpoint X t))
      (hqt : ∀ a, IsColimitDiagram (qBar a ≫ arrowEndpoint X t)) :
      IsColimitDiagram (e ≫ arrowEndpoint X t) := by
    let Pt (a : A) := P a ≫ arrowEndpoint X t
    let qBart (a : A) := qBar a ≫ arrowEndpoint X t
    have hqtBase (a : A) : simplicialJoinInl (K a) Δ[0] ≫ qBart a = Pt a := by
      dsimp only [qBart, Pt]
      rw [← Category.assoc]
      exact congrArg (· ≫ arrowEndpoint X t) (hqBase a)
    have hvt : simplicialJoinInl _ Δ[0] ≫ (v ≫ arrowEndpoint X t) = Sigma.desc qBart := by
      rw [← Category.assoc, hv]; exact Sigma.hom_ext _ _ fun a ↦ by simp [qBart]
    let c' := (simplicialUndercategoryVertexEquiv (Sigma.desc qBart)).symm ⟨v ≫ arrowEndpoint X t, hvt⟩
    have hc' : (simplicialUndercategoryVertexEquiv (Sigma.desc qBart) c').val =
        v ≫ arrowEndpoint X t :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hLeftCol : IsInfinityColimit (Sigma.desc Pt)
        ((coproductColimitLeftMap Pt qBart hqtBase).app (op ⦋0⦌) c') := by
      rw [isInfinityColimit_iff_isColimitDiagram, coproductColimitLeftMap,
        simplicialUndercategoryVertexEquiv_change, Category.comp_id]
      change IsColimitDiagram (joinMapLeft (Y := (Δ[0] : SSet.{u})) inl ≫
        (simplicialUndercategoryVertexEquiv (Sigma.desc qBart) c').val)
      rw [hc', ← Category.assoc, hφ]
      exact ht
    have hRight := (isInfinityColimit_coproductColimitSpan_iff Pt qBart hqtBase hqt c').1 hLeftCol
    rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, coproductColimitRightMap,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id] at hRight
    change IsColimitDiagram (joinMapLeft (Y := (Δ[0] : SSet.{u})) pts ≫
      (simplicialUndercategoryVertexEquiv (Sigma.desc qBart) c').val) at hRight
    rw [hc', ← Category.assoc] at hRight
    exact hRight
  have heCartBase : IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫ e) := by
    refine (isCartesianTransformation_iff_cartesianEdges _).2 fun f ↦ ?_
    let a : A := ((SSet.yonedaEquiv f).obj 0).as
    have hfDeg : f = stdSimplex.isTerminalObj₀.from Interval ≫ discreteNerveVertex A a := by
      apply SSet.yonedaEquiv.injective
      refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have h0 : ((SSet.yonedaEquiv f).obj 0).as = ((SSet.yonedaEquiv f).obj j).as :=
        Discrete.eq_of_hom ((SSet.yonedaEquiv f).map (homOfLE (Fin.zero_le j)))
      exact Discrete.ext h0.symm
    rw [hfDeg, Category.assoc]
    exact hp.isCartesianEdge_comp_of_apply_eq (stdSimplex.isTerminalObj₀.from Interval) rfl _
  have heTruncBase (x : (nerve (Discrete A)) _⦋0⦌) :
      IsTruncatedMorphism k (arrowVertexEdge
        ((simplicialRightConeDiagram.app _ ≫ e).app (op ⦋0⦌) x)) := by
    obtain ⟨⟨a⟩, rfl⟩ := nerveVertex_surjective x
    have hEq : (simplicialRightConeDiagram.app _ ≫ e).app (op ⦋0⦌) (nerveVertex (Discrete.mk a)) =
        SSet.yonedaEquiv (simplicialRightConePoint.app (K a) ≫ qBar a) := by
      have hVert : (simplicialRightConeDiagram.app (nerve (Discrete A)) ≫ e).app (op ⦋0⦌)
          (nerveVertex (Discrete.mk a)) =
          SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialRightConeDiagram.app _ ≫ e) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rw [hVert]
      congr 1
      dsimp only [e, pts, joinMapLeft]
      rw [← Category.assoc, ← Category.assoc]
      change (discreteNerveVertex A a ≫ (simplicialJoinInl _ Δ[0] ≫
        simplicialJoinBifunctor.map (((discreteNerveIsoCoproduct A).hom ≫
          Limits.Sigma.map fun a ↦ simplicialRightConePoint.app (K a)) ×ₘ 𝟙 Δ[0]))) ≫ v = _
      rw [simplicialJoinInl_naturality, Category.assoc, Category.assoc, hv]
      simp only [Category.assoc]
      rw [← Category.assoc (discreteNerveVertex A a) (discreteNerveIsoCoproduct A).hom,
        discreteNerveVertex_comp_hom, Limits.Sigma.ι_map_assoc,
        Limits.Sigma.ι_comp_desc]
    rw [hEq]
    exact (hqRes a).2
  obtain ⟨heCart, heApex⟩ := hCopDesc e (heCol 0 h₀ hq0) (heCol 1 h₁ hq1) heCartBase heTruncBase
  have hApexEq : simplicialRightConePoint.app (∐ K) ≫ α =
      simplicialRightConePoint.app (nerve (Discrete A)) ≫ e := by
    dsimp only [e]
    rw [← hφ, ← Category.assoc, ← Category.assoc]
    change simplicialJoinInr _ Δ[0] ≫ simplicialJoinBifunctor.map (inl ×ₘ 𝟙 Δ[0]) ≫ v =
      simplicialJoinInr _ Δ[0] ≫ simplicialJoinBifunctor.map (pts ×ₘ 𝟙 Δ[0]) ≫ v
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  refine ⟨isCartesianTransformation_rightCone_of_radial hp α hCartBase fun x ↦ ?_,
    hApexEq.symm ▸ heApex⟩
  -- Every vertex `x` of `∐ K` lies in some `K a`; use the 2-simplex `y → ∞_a → ∞` inside `v`.
  obtain ⟨⟨a⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
      (coproductIsCoproduct K)) x
  let edgeStage : Interval ⟶ ∐ fun a ↦ simplicialRightCone (K a) :=
    rightConeRadialEdge (K a) y ≫ Limits.Sigma.ι (fun a ↦ simplicialRightCone (K a)) a
  let τ : (Δ[2] : SSet.{u}) ⟶ simplicialRightCone (∐ fun a ↦ simplicialRightCone (K a)) :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (edgeStage ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ ≫ v = rightConeRadialEdge (K a) y ≫ qBar a := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        simplicialJoinInl Interval Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [τ, edgeStage]
    rw [← Category.assoc, ← Category.assoc, hInl, simplicialJoinInl_naturality,
      Category.assoc, Category.assoc]
    change rightConeRadialEdge (K a) y ≫ Limits.Sigma.ι (fun a ↦ simplicialRightCone (K a)) a ≫
      (simplicialJoinInl (∐ fun b ↦ simplicialRightCone (K b)) Δ[0] ≫ v) = _
    rw [hv, Limits.Sigma.ι_comp_desc]
  have hτ_face (c : Fin 2) : stdSimplex.δ c.castSucc ≫ τ =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.δ c ≫ edgeStage) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    have hD : stdSimplex.δ c.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ c ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ c) (𝟙 ⦋0⦌)
      have hnat : simplicialJoinBifunctor.map (stdSimplex.δ c ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ c) (𝟙 ⦋0⦌)) := by
        rw [CategoryTheory.Functor.map_id] at hn; exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      fin_cases c <;> exact congrArg stdSimplex.map (by decide)
    dsimp only [τ]
    rw [← Category.assoc, hD, Category.assoc, ← CategoryTheory.Functor.map_comp,
      CategoryTheory.prod_comp, Category.id_comp]
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ ≫ v =
      rightConeRadialEdge (nerve (Discrete A)) (nerveVertex (Discrete.mk a)) ≫ e := by
    have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr Δ[0] Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    have hE0 : stdSimplex.δ (0 : Fin 2) ≫ edgeStage =
        SSet.const (nerveVertex (Discrete.mk a)) ≫ pts := by
      dsimp only [edgeStage, rightConeRadialEdge, pts]
      rw [← Category.assoc, ← Category.assoc, hInr, simplicialJoinInr_naturality, Category.id_comp]
      have hVert : SSet.const (nerveVertex (Discrete.mk a)) = discreteNerveVertex A a := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [hVert, ← Category.assoc, discreteNerveVertex_comp_hom, Limits.Sigma.ι_map]
      rfl
    rw [← Category.assoc]
    have h0 := hτ_face 0
    simp only [Fin.castSucc_zero, hE0] at h0
    rw [h0]
    dsimp only [e, rightConeRadialEdge, joinMapLeft]
    change ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const (nerveVertex (Discrete.mk a)) ≫ pts) ×ₘ 𝟙 Δ[0])) ≫ v =
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const (nerveVertex (Discrete.mk a)) ×ₘ 𝟙 Δ[0])) ≫
        simplicialJoinBifunctor.map (pts ×ₘ 𝟙 Δ[0]) ≫ v
    simp only [Category.assoc]
    rw [← simplicialJoinBifunctor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp]
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ ≫ v = rightConeRadialEdge (∐ K) x ≫ α := by
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl Δ[0] Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    have hE1 : stdSimplex.δ (1 : Fin 2) ≫ edgeStage = SSet.const x ≫ inl := by
      dsimp only [edgeStage, rightConeRadialEdge, inl]
      rw [← Category.assoc, ← Category.assoc, hInl, simplicialJoinInl_naturality, Category.assoc]
      have hxEq : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) = SSet.const y ≫ Limits.Sigma.ι K a := by
        rw [SSet.const_comp]; exact congrArg SSet.const hy.symm
      rw [hxEq, Category.assoc, Limits.Sigma.ι_map]
      rfl
    rw [← Category.assoc]
    have h1 := hτ_face 1
    simp only [Fin.castSucc_one, hE1] at h1
    rw [h1, ← hφ]
    dsimp only [rightConeRadialEdge, joinMapLeft]
    change ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const x ≫ inl) ×ₘ 𝟙 Δ[0])) ≫ v =
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 Δ[0])) ≫
        simplicialJoinBifunctor.map (inl ×ₘ 𝟙 Δ[0]) ≫ v
    simp only [Category.assoc]
    rw [← simplicialJoinBifunctor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp]
  have hFirst : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ v)) := by
    rw [hτ₂]; exact (isCartesianTransformation_iff_cartesianEdges _).1 (hqRes a).1 _
  have hLast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ (τ ≫ v)) := by
    rw [hτ₀]; exact (isCartesianTransformation_iff_cartesianEdges e).1 heCart _
  have hLong := (hp.isCartesianEdge_first_iff_long (τ ≫ v) hLast).1 hFirst
  rwa [hτ₁] at hLong

/-- Helper: a subcomplex of a `w`-small simplicial set is `w`-small. -/
private theorem small_subcomplex {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (A : K.Subcomplex) :
    FunctorToTypes.Small.{w} (A : SSet.{u}) :=
  fun _ ↦ small_of_injective (f := Subtype.val) Subtype.val_injective

/-- Helper: a coproduct of `w`-small shapes over a `w`-small index type is `w`-small. -/
private theorem small_sigma {A : Type u} [Small.{w} A] {K : A → SSet.{u}}
    (hK : ∀ a, FunctorToTypes.Small.{w} (K a)) :
    FunctorToTypes.Small.{w} (∐ K) := by
  have : ∀ a, FunctorToTypes.Small.{w} (K a) := hK
  intro d
  let e : ((∐ K).obj d) ≅ (Σ a : A, (K a).obj d) :=
    (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) K) ≪≫
      Types.coproductIso _
  exact small_of_injective (f := e.hom) (CategoryTheory.mono_iff_injective e.hom |>.1 inferInstance)

/-- Descent holds for every `d`-skeleton `skel K d` of a `w`-small simplicial set `K`. -/
private theorem hasTruncatedDescentOfShape_skel {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    {k : ℤ} (hk : -2 ≤ k)
    (hHornDesc : HasTruncatedDescentOfShape k (Λ[2, 0] : SSet.{u}) X)
    (d : ℕ) :
    ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K],
      HasTruncatedDescentOfShape k (skel K d : SSet.{u}) X := by
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have hp := (hUniv (⊥_ SSet.{u})).1
  induction d with
  | zero =>
    intro K _
    exact hasTruncatedDescentOfShape_of_isInitial hp (isInitialSkelZero K) hk
  | succ d ih =>
    intro K _
    let Cell := SSet.relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι d
    have : Small.{w} Cell :=
      small_of_injective (f := fun c : Cell ↦ c.simplex) fun c₁ c₂ h ↦ by
        ext; exact h
    have : FunctorToTypes.Small.{w} (skel K d : SSet.{u}) := small_subcomplex _
    have : FunctorToTypes.Small.{w} (skel K (d + 1) : SSet.{u}) := small_subcomplex _
    have : FunctorToTypes.Small.{w} (∂Δ[d] : SSet.{u}) := small_finite
    have : FunctorToTypes.Small.{w} (∐ fun _ : Cell ↦ (∂Δ[d] : SSet.{u})) :=
      small_sigma (fun _ ↦ small_finite)
    have : FunctorToTypes.Small.{w} (∐ fun _ : Cell ↦ (Δ[d] : SSet.{u})) :=
      small_sigma (fun _ ↦ small_finite)
    have hBdDesc : HasTruncatedDescentOfShape k (∂Δ[d] : SSet.{u}) X := by
      let eBd : (skel (∂Δ[d] : SSet.{u}) d : SSet.{u}) ≅ (∂Δ[d] : SSet.{u}) :=
        SSet.Subcomplex.eqToIso (skel_eq_top (∂Δ[d] : SSet.{u}) d) ≪≫
          SSet.Subcomplex.topIso (∂Δ[d] : SSet.{u})
      exact hasTruncatedDescentOfShape_of_iso eBd (ih (∂Δ[d] : SSet.{u}))
    exact hasTruncatedDescentOfShape_of_isPushout
      (SSet.relativeCellComplexOfMono.isPushout (⊥ : K.Subcomplex).ι d).flip
      (fun f ↦ hColim f) (fun f ↦ hColim f) (fun f ↦ hColim f) (fun f ↦ hColim f)
      (hUniv _) (hUniv _) (hUniv _)
      (hasTruncatedDescentOfShape_sigma hColim hUniv hDis (fun _ ↦ small_finite) hk
        (fun _ ↦ hBdDesc))
      (ih K)
      (hasTruncatedDescentOfShape_sigma hColim hUniv hDis (fun _ ↦ small_finite) hk
        (fun _ ↦ hasTruncatedDescentOfShape_stdSimplex hp d))
      hHornDesc

/-- Descent holds for every finite-dimensional `w`-small simplicial set `K`. -/
private theorem hasTruncatedDescentOfShape_of_hasDimensionLT {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    {k : ℤ} (hk : -2 ≤ k)
    (hHornDesc : HasTruncatedDescentOfShape k (Λ[2, 0] : SSet.{u}) X)
    (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (d : ℕ) [K.HasDimensionLT d] :
    HasTruncatedDescentOfShape k K X := by
  let e : (skel K d : SSet.{u}) ≅ K := Subcomplex.eqToIso (skel_eq_top K d) ≪≫ Subcomplex.topIso K
  exact hasTruncatedDescentOfShape_of_iso e
    (hasTruncatedDescentOfShape_skel hColim hUniv hDis hk hHornDesc d K)

/-- Helper: `nerve (ULift.{u} ℕ)` is `w`-small for every universe `w`. -/
private theorem small_natNerve : FunctorToTypes.Small.{w} (nerve (ULift.{u} ℕ)) := by
  intro d
  exact small_of_injective
    (f := fun s : (nerve (ULift.{u} ℕ)).obj d ↦ fun i : Fin (d.unop.len + 1) ↦ (s.obj i).down)
    (fun s t h ↦ CategoryTheory.Functor.ext
      (fun i ↦ ULift.ext (congrFun h i)) (fun _ _ _ ↦ Subsingleton.elim _ _))

/-- Descent holds for `nerve (ULift.{u} ℕ)` via its cofinal 1-dimensional spine `natSpine`. -/
private theorem hasTruncatedDescentOfShape_natNerve {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    {k : ℤ} (hk : -2 ≤ k)
    (hHornDesc : HasTruncatedDescentOfShape k (Λ[2, 0] : SSet.{u}) X) :
    HasTruncatedDescentOfShape k (nerve (ULift.{u} ℕ)) X := by
  have : FunctorToTypes.Small.{w} (nerve (ULift.{u} ℕ)) := small_natNerve
  have : FunctorToTypes.Small.{w} (natSpine.{u} : SSet.{u}) := small_subcomplex _
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have hp := (hUniv (⊥_ SSet.{u})).1
  have hSpineDesc : HasTruncatedDescentOfShape k (natSpine.{u} : SSet.{u}) X :=
    hasTruncatedDescentOfShape_of_hasDimensionLT hColim hUniv hDis hk hHornDesc
      (natSpine.{u} : SSet.{u}) 2
  intro α h₀ h₁ hCartBase hTruncBase
  let α' := simplicialRightConeFunctor.map natSpine.{u}.ι ≫ α
  have h₀' : IsColimitDiagram (α' ≫ arrowEndpoint X 0) := by
    rw [Category.assoc]
    exact (isCofinal_natSpine_ι.isColimitDiagram_reindex_iff (α ≫ arrowEndpoint X 0)).2 h₀
  have h₁' : IsColimitDiagram (α' ≫ arrowEndpoint X 1) := by
    rw [Category.assoc]
    exact (isCofinal_natSpine_ι.isColimitDiagram_reindex_iff (α ≫ arrowEndpoint X 1)).2 h₁
  have hBaseEq : simplicialRightConeDiagram.app (natSpine.{u} : SSet.{u}) ≫ α' =
      natSpine.{u}.ι ≫ simplicialRightConeDiagram.app _ ≫ α := by
    dsimp only [α']
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ α) (simplicialRightConeDiagram.naturality natSpine.{u}.ι).symm
  obtain ⟨hCart', hApex'⟩ := hSpineDesc α' h₀' h₁'
    (by rw [hBaseEq]; exact fun u ↦ hCartBase (u ≫ natSpine.{u}.ι))
    (fun x ↦ by rw [hBaseEq]; exact hTruncBase (natSpine.{u}.ι.app (op ⦋0⦌) x))
  have hApexEq : simplicialRightConePoint.app (natSpine.{u} : SSet.{u}) ≫ α' =
      simplicialRightConePoint.app (nerve (ULift.{u} ℕ)) ≫ α := by
    dsimp only [α']
    rw [← Category.assoc]
    have hnat := simplicialRightConePoint.naturality natSpine.{u}.ι
    change 𝟙 _ ≫ simplicialRightConePoint.app _ = _ at hnat
    rw [Category.id_comp] at hnat
    exact congrArg (· ≫ α) hnat.symm
  refine ⟨isCartesianTransformation_rightCone_of_radial hp α hCartBase fun x ↦ ?_,
    hApexEq ▸ hApex'⟩
  -- Every vertex `x` of `nerve (ULift ℕ)` lies in `natSpine`!
  have hxMem : x ∈ (natSpine.{u}).obj (op ⦋0⦌) := Nat.le_succ _
  let x' : (natSpine.{u} : SSet.{u}) _⦋0⦌ := ⟨x, hxMem⟩
  have hRadEq : rightConeRadialEdge (nerve (ULift.{u} ℕ)) x ≫ α =
      rightConeRadialEdge (natSpine.{u} : SSet.{u}) x' ≫ α' := by
    dsimp only [α']
    rw [← Category.assoc, rightConeRadialEdge_naturality]
    rfl
  rw [hRadEq]
  exact (isCartesianTransformation_iff_cartesianEdges α').1 hCart' _

/-- **HTT Theorem 6.4.4.5: `(1) ⇒ (5)`.** Pushout descent for `k`-truncated morphisms (`-2 ≤ k`),
together with `w`-small colimits, universal `w`-small colimits, and disjoint coproducts, implies
colimit descent for `k`-truncated morphisms along every `w`-small simplicial set `K`. -/
theorem hasSmallTruncatedDescent_of_pushoutDescent {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    {k : ℤ} (hk : -2 ≤ k)
    (hPD : HasTruncatedPushoutDescent k X) :
    HasSmallTruncatedDescent.{u, w} k X := by
  have : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_finite
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have hp := (hUniv (⊥_ SSet.{u})).1
  have hHornDesc : HasTruncatedDescentOfShape k (Λ[2, 0] : SSet.{u}) X :=
    (hasTruncatedPushoutDescent_iff_horn20 (fun d ↦ hColim d) (hUniv Λ[2, 0]) hk).1 hPD
  intro K _
  let F := natSkeletalDiagram K
  have hSmallStage (i : ULift.{u} ℕ) : FunctorToTypes.Small.{w} (F.obj i).left :=
    small_subcomplex (natSkeleta K i)
  refine hasTruncatedDescentOfShape_of_decomposition F
    (isRightAnodyne_nerveInclusion_natSkeletalDiagram K) ?_ ?_ ?_ (fun d ↦ hColim d) hp ?_ ?_
  · intro x
    refine ⟨ULift.up 0, ⟨x, K.mem_skeleton x (Nat.lt_succ_self 0)⟩, rfl⟩
  · intro i d
    have := hSmallStage i
    exact hColim d
  · intro i
    have := hSmallStage i
    exact hUniv _
  · intro i
    have := hSmallStage i
    have : (F.obj i).left.HasDimensionLT (i.down + 1) := hasDimensionLT_skeleton K _
    exact hasTruncatedDescentOfShape_of_hasDimensionLT hColim hUniv hDis hk hHornDesc
      (F.obj i).left (i.down + 1)
  · exact hasTruncatedDescentOfShape_natNerve hColim hUniv hDis hk hHornDesc

/-- **HTT Theorem 6.4.4.5: `(5) ⇒ (1)`.** General small-colimit descent specializes immediately
to pushout descent (`K = Λ[2, 0]`). -/
theorem hasTruncatedPushoutDescent_of_smallTruncatedDescent {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {k : ℤ} (hk : -2 ≤ k)
    (hDesc : HasSmallTruncatedDescent.{u, w} k X) :
    HasTruncatedPushoutDescent k X := by
  have : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_finite
  exact (hasTruncatedPushoutDescent_iff_horn20 (fun d ↦ hColim d) (hUniv Λ[2, 0]) hk).2
    (hDesc Λ[2, 0])

/-- Under universal small colimits, the printed form of `(5)` is equivalent to its biconditional
form (`p` is a colimit diagram iff `α` is Cartesian and `α(∞)` is `k`-truncated). -/
theorem hasSmallTruncatedDescent_iff_hasSmallTruncatedDescentIff {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X) (k : ℤ) :
    HasSmallTruncatedDescent.{u, w} k X ↔ HasSmallTruncatedDescentIff.{u, w} k X := by
  constructor
  · intro hDesc K _ α h₁ hCart hTrunc
    refine ⟨fun h₀ ↦ hDesc K α h₀ h₁ hCart hTrunc, fun ⟨hCartAll, _⟩ ↦ ?_⟩
    exact (hasUniversalColimitsOfShape_iff_cartesianTransformation (hUniv K).1
      (exists_isInfinityColimit_of_admits (fun d ↦ hColim d))).1 (hUniv K) α hCartAll h₁
  · intro hIff K _ α h₀ h₁ hCart hTrunc
    exact (hIff K α h₁ hCart hTrunc).1 h₀

/-! ### Section 5: Right-fibration classifier `(4)` ↔ small-colimit descent `(5)` and main TFAE -/

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

/-- Transfer of `HasSimplicialHomotopyInverse` on section-space restriction along base change
`pullback.snd p f` for any diagram `b` into the pullback base. -/
private theorem hasSimplicialHomotopyInverse_sectionRestriction_baseChange
    {E S T A B : SSet.{u}} {p : E ⟶ S} (hp : leftFibrations p) (f : T ⟶ S)
    (b : B ⟶ T) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (b ≫ f)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (pullback.snd p f) b) := by
  have hq := leftFibrations.of_isPullback (IsPullback.of_hasPullback p f) hp
  let : (sectionSpace p (b ≫ f)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i ≫ b ≫ f)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace (pullback.snd p f) b).KanComplex := kanComplex_sectionSpace_left hq _
  let : (sectionSpace (pullback.snd p f) (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hq _
  let a := sectionSpaceBaseChange p f b (b ≫ f) rfl
  let c := sectionSpaceBaseChange p f (i ≫ b) (i ≫ b ≫ f) (Category.assoc i b f)
  have hsq : sectionSpaceRestriction i p (b ≫ f) ≫ c =
      a ≫ sectionSpaceRestriction i (pullback.snd p f) b := by
    apply sectionSpace_hom_ext
    rw [sectionSpaceBaseChange_val, sectionSpaceHomEquiv_comp_restriction, sectionSpaceBaseChange_unit]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.id_comp
        (sectionSpaceRestriction i p (b ≫ f)), sectionSpaceHomEquiv_comp_restriction]
    · simp
  have : IsIso a := inferInstance
  have : IsIso c := inferInstance
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ a c hsq, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ (inv a) (inv c)
  rw [IsIso.eq_inv_comp]
  symm
  calc sectionSpaceRestriction i p (b ≫ f)
      = (sectionSpaceRestriction i p (b ≫ f) ≫ c) ≫ inv c := by
          rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    _ = (a ≫ sectionSpaceRestriction i (pullback.snd p f) b) ≫ inv c := by rw [hsq]
    _ = a ≫ sectionSpaceRestriction i (pullback.snd p f) b ≫ inv c := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Classifier Limit Criterion.** For any functor `χ : (Xᵒᵖ)↑ → 𝒮` classifying the right
fibration `𝒪_X^{(k)} → X` (i.e. linked by a covariant zigzag to `(𝒪_X^{(k)} → X)ᵒᵖ↑`), `χ` sends
the opposite of a cocone `q : K▷ → X` to a limit cone in `spaces.{u}` if and only if the section
restriction `Map_X(K▷, 𝒪_X^{(k)}) → Map_X(K, 𝒪_X^{(k)})` has a simplicial homotopy inverse. -/
theorem isLimitDiagram_classifier_iff_sectionRestriction {X : SSet.{u}} [X.Quasicategory]
    (hpCart : IsCartesianFibration (arrowEndpoint X 1))
    {k : ℤ} {χ : (SSet.uliftFunctor.{u + 1, u}).obj X.op ⟶ spaces.{u}}
    (hClass : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map
        (SSet.opFunctor.map (truncatedArrowPullbackTarget k X))))
      (Over.mk (pullback.snd pointedSpacesProjection χ)))
    {K : SSet.{u}} (q : simplicialRightCone K ⟶ X) :
    letI : IsIso (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) :=
      isIso_uliftLeftConeProjection_id K.op
    IsLimitDiagram
      (inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (oppositeCoconeDiagram q) ≫ χ) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialRightConeDiagram.app K)
          (truncatedArrowPullbackTarget k X) q) := by
  let : IsIso (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) :=
    isIso_uliftLeftConeProjection_id K.op
  let p := truncatedArrowPullbackTarget k X
  have hpR : IsRightFibration p := isRightFibration_truncatedArrowPullbackTarget k hpCart
  have hp : rightFibrations p := (isRightFibration_iff_rightFibrations p).1 hpR
  let pOp := SSet.opFunctor.map p
  have hpOp : leftFibrations pOp :=
    (isLeftFibration_iff_leftFibrations pOp).1 (isLeftFibration_op_of_isRightFibration hpR)
  have hpLift : leftFibrations (UL.map pOp) := by
    apply (leftFibrations_iff_op_rightFibrations _).2
    change rightFibrations (UL.map (SSet.opFunctor.map pOp))
    exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations pOp).1 hpOp)
  let qOp := oppositeCoconeDiagram q
  let eL : UL.obj (simplicialLeftCone K.op) ≅ simplicialLeftCone (UL.obj K.op) :=
    liftLeftConeIso.{u, u + 1} K.op
  have heL : eL.hom = uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op)) := by
    dsimp only [eL, uliftLeftConeProjection]
    rw [UL.map_id, Category.id_comp]
  let b' : simplicialLeftCone (UL.obj K.op) ⟶ UL.obj X.op :=
    inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) ≫ UL.map qOp
  let i' := simplicialLeftConeDiagram.app (UL.obj K.op)
  let iOp := simplicialLeftConeDiagram.app K.op
  have hqConeEq :
      inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone K.op))) ≫
        UL.map qOp ≫ χ = b' ≫ χ := by
    simp only [b', Category.assoc]
  rw [hqConeEq, isLimitDiagram_iff_pointedSectionRestriction (b' ≫ χ),
    hasSimplicialHomotopyInverse_sectionRestriction_baseChange
      leftFibrations_pointedSpacesProjection χ b' i']
  rw [show HasSimplicialHomotopyInverse (sectionSpaceRestriction i' (pullback.snd pointedSpacesProjection χ) b') ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i' (UL.map pOp) b') from
      (hClass.sectionRestriction_iff b' i').symm]
  -- Compare `sectionSpaceRestriction i' (UL.map pOp) b'` with `UL.map (sectionSpaceRestriction iOp pOp qOp)`.
  have hLift : HasSimplicialHomotopyInverse (sectionSpaceRestriction i' (UL.map pOp) b') ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction iOp pOp qOp) := by
    have hb : UL.map qOp ≫ (Iso.refl (UL.obj X.op)).hom = eL.hom ≫ b' := by
      rw [Iso.refl_hom, Category.comp_id, heL]
      dsimp only [b']
      rw [IsIso.hom_inv_id_assoc]
    have hi : UL.map iOp ≫ eL.hom = (Iso.refl (UL.obj K.op)).hom ≫ i' := by
      rw [Iso.refl_hom, Category.id_comp]
      exact liftLeftConeIso_inclusion.{u, u + 1} K.op
    have hib : UL.map (iOp ≫ qOp) ≫ (Iso.refl (UL.obj X.op)).hom =
        (Iso.refl (UL.obj K.op)).hom ≫ i' ≫ b' := by
      rw [UL.map_comp, Category.assoc, hb, ← Category.assoc, hi, Iso.refl_hom,
        Category.id_comp, Category.id_comp]
    have hsq := uliftSectionSpaceIso_restriction.{u, u + 1} iOp pOp qOp
      (Iso.refl _) eL (Iso.refl _) i' b' hi hb
    rw [@hasSimplicialHomotopyInverse_iff_geometric _ _ (kanComplex_sectionSpace_left hpLift b')
          (kanComplex_sectionSpace_left hpLift (i' ≫ b')),
      @hasSimplicialHomotopyInverse_iff_geometric _ _ (kanComplex_sectionSpace_left hpOp qOp)
          (kanComplex_sectionSpace_left hpOp (iOp ≫ qOp)),
      ← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1},
      ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
        (UL.map (sectionSpaceRestriction iOp pOp qOp))
        (uliftSectionSpaceIso.{u, u + 1} pOp (iOp ≫ qOp) (Iso.refl _) (Iso.refl _) (i' ≫ b') hib).hom,
      hsq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    change simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' (UL.map pOp) b') ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' (UL.map pOp ≫ 𝟙 _) b')
    rw [Category.comp_id]
  rw [hLift,
    @hasSimplicialHomotopyInverse_iff_geometric _ _ (kanComplex_sectionSpace_left hpOp qOp)
      (kanComplex_sectionSpace_left hpOp (iOp ≫ qOp)),
    @hasSimplicialHomotopyInverse_iff_geometric _ _ (kanComplex_sectionSpace_right hp q)
      (kanComplex_sectionSpace_right hp (simplicialRightConeDiagram.app K ≫ q))]
  -- Compare `iOp` on `qOp = oppositeCoconeDiagram q` with `opFunctor.map (simplicialRightConeDiagram.app K)` on `q.op`.
  have hShape := geometric_sectionSpaceRestriction_iff_of_shapeIso pOp (SSet.opFunctor.map q)
    (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).symm iOp
  have hInlEq : iOp ≫ (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
      SSet.opFunctor.map (simplicialRightConeDiagram.app K) := by
    have hF := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed K ⦋0⦌
    change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K.op ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv = _
    rw [← hF, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl
  change simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (iOp ≫ (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        pOp (SSet.opFunctor.map q)) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction iOp pOp qOp) at hShape
  rw [hInlEq] at hShape
  exact hShape.symm.trans (geometric_sectionSpaceRestriction_iff_op p q _).symm

/-- **HTT Theorem 6.4.4.5(4) (existential invariance).** The canonical classifying functor
`truncatedRightFibrationClassifier k X` preserves `w`-small limits if and only if *some* functor
classifying the right fibration `𝒪_X^{(k)} → X` preserves `w`-small limits. -/
theorem rightFibrationClassifierPreservesSmallLimits_iff_exists {X : SSet.{u}} [X.Quasicategory]
    (hpCart : IsCartesianFibration (arrowEndpoint X 1)) (k : ℤ) :
    RightFibrationClassifierPreservesSmallLimits.{u, w} k X ↔
      ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj X.op ⟶ spaces.{u},
        LeftFibrationCovariantZigzag
          (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map
            (SSet.opFunctor.map (truncatedArrowPullbackTarget k X))))
          (Over.mk (pullback.snd pointedSpacesProjection χ)) ∧
        PreservesSmallColimitsAsSpaceLimits.{u, w} χ := by
  let p := truncatedArrowPullbackTarget k X
  have hpOp : leftFibrations (SSet.opFunctor.map p) :=
    (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_op_of_isRightFibration (isRightFibration_truncatedArrowPullbackTarget k hpCart))
  have hCan := smallLeftFibration_classification (SSet.opFunctor.map p) hpOp
  constructor
  · intro h
    exact ⟨truncatedRightFibrationClassifier k X, hCan, h⟩
  · rintro ⟨χ, hClass, hχ⟩ K _ q hq
    exact (isLimitDiagram_classifier_iff_sectionRestriction hpCart hCan q).2
      ((isLimitDiagram_classifier_iff_sectionRestriction hpCart hClass q).1 (hχ K q hq))

/-! #### Direction `(4) ⇒ (5)` -/

/-- Helper: any map sending all 1-simplices to `p`-Cartesian edges lands in `cartesianEdgeSubcomplex p`. -/
private theorem range_le_cartesianEdgeSubcomplex_of_edges {K X Y : SSet.{u}} {p : X ⟶ Y}
    (f : K ⟶ X) (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ K, IsCartesianEdge p (e ≫ f)) :
    SSet.Subcomplex.range f ≤ cartesianEdgeSubcomplex p := by
  rintro d _ ⟨x, rfl⟩
  obtain ⟨d⟩ := d
  exact (mem_cartesianEdgeSubcomplex_iff _).2 fun a ↦ by
    have hEq : SSet.yonedaEquiv.symm (f.app (op d) x) = SSet.yonedaEquiv.symm x ≫ f := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hEq, ← Category.assoc]
    exact hf (a ≫ SSet.yonedaEquiv.symm x)

/-- Helper: Cartesian edges of `truncatedArrowTarget k X` are precisely Cartesian edges of `arrowEndpoint X 1`. -/
private theorem isCartesianEdge_truncatedArrowTarget_iff {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (k : ℤ)
    (e : Interval ⟶ (truncatedArrowFullSubcategory k X : SSet.{u})) :
    IsCartesianEdge (truncatedArrowTarget k X) e ↔
      IsCartesianEdge (arrowEndpoint X 1) (e ≫ (truncatedArrowFullSubcategory k X).ι) := by
  rw [isCartesianEdge_arrowClassTarget_iff (isPullbackStableArrowClass_truncatedMorphismClass k X)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp) e,
    ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]

/-- Helper: every edge of a map landing in `𝒪_X^{(k)}` maps to a Cartesian edge in `Fun(Δ¹, X)`. -/
private theorem isCartesianEdge_of_map_pullbackSubcategory {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (k : ℤ)
    (f : K ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u})) (e : Interval ⟶ K) :
    IsCartesianEdge (arrowEndpoint X 1)
      (e ≫ f ≫ (truncatedArrowPullbackSubcategory k X).ι ≫ (truncatedArrowFullSubcategory k X).ι) := by
  have hC := (mem_cartesianEdgeSubcomplex_iff _).1 ((f.app (op ⦋1⦌) (SSet.yonedaEquiv e)).property) (𝟙 _)
  rw [Category.id_comp] at hC
  have hEq : SSet.yonedaEquiv.symm (((truncatedArrowPullbackSubcategory k X).ι.app (op ⦋1⦌))
      (f.app (op ⦋1⦌) (SSet.yonedaEquiv e))) =
      e ≫ f ≫ (truncatedArrowPullbackSubcategory k X).ι := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
  change IsCartesianEdge (truncatedArrowTarget k X)
    (SSet.yonedaEquiv.symm (((truncatedArrowPullbackSubcategory k X).ι.app (op ⦋1⦌))
      (f.app (op ⦋1⦌) (SSet.yonedaEquiv e)))) at hC
  rw [hEq] at hC
  have hRes := (isCartesianEdge_truncatedArrowTarget_iff hp k _).1 hC
  simpa only [Category.assoc] using hRes

/-- Helper: invariance of `IsIso (homMk E)` under equality of underlying 1-simplices. -/
private theorem isIso_homMk_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {x₁ y₁ x₂ y₂ : C _⦋0⦌} (E₁ : C.Edge x₁ y₁) (E₂ : C.Edge x₂ y₂) (h : E₁.edge = E₂.edge) :
    IsIso (SSet.HomotopyCategory.homMk E₁) ↔ IsIso (SSet.HomotopyCategory.homMk E₂) := by
  have hx : x₁ = x₂ := E₁.src_eq.symm.trans ((congrArg (C.δ 1) h).trans E₂.src_eq)
  have hy : y₁ = y₂ := E₁.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans E₂.tgt_eq)
  subst hx; subst hy
  have hE : E₁ = E₂ := by cases E₁; cases E₂; cases h; rfl
  rw [hE]

/-- Helper: every degenerate edge in a quasicategory is an equivalence edge. -/
private theorem isEquivalenceEdge_degenerate {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsEquivalenceEdge (stdSimplex.isTerminalObj₀.from Interval ≫ SSet.const x) := by
  have hEq : (stdSimplex.isTerminalObj₀.from Interval ≫ SSet.const x) =
      SSet.yonedaEquiv.symm (X.σ 0 x) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have h1 : SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Interval) =
        (Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by
      apply stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [h1]
    have hnat : (SSet.const x).app (op ⦋1⦌)
        ((Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
        X.map (SimplexCategory.σ (0 : Fin 1)).op
          ((SSet.const x).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) :=
      ConcreteCategory.congr_hom ((SSet.const x).naturality (SimplexCategory.σ (0 : Fin 1)).op)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    exact hnat.trans (congrArg (X.map (SimplexCategory.σ (0 : Fin 1)).op) (SSet.yonedaEquiv_const x))
  change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv _)))
  refine (isIso_homMk_of_edge_eq _ (SSet.Edge.id x) (by rw [hEq, Equiv.apply_symm_apply]; rfl)).2 ?_
  rw [SSet.HomotopyCategory.homMk_id]; infer_instance

/-- Helper: endpoints of `arrowVertexEquiv X v`. -/
private theorem arrowVertexEquiv_δ {X : SSet.{u}} (v : (Ar X) _⦋0⦌) (i : Fin 2) :
    stdSimplex.δ i ≫ arrowVertexEquiv X v =
      SSet.const ((arrowEndpoint X (1 - i)).app (op ⦋0⦌) v) := by
  have hEnd (b : Fin 2) : stdSimplex.δ (1 - b) ≫ arrowVertexEquiv X v =
      SSet.const ((arrowEndpoint X b).app (op ⦋0⦌) v) := by
    let cv : (Δ[0] : SSet.{u}) ⟶ Ar X := SSet.const v
    have h1 := LeanFormalizations.Quasicategories.curry_arrowEndpoint b (uncurry cv)
    rw [curry_uncurry] at h1
    have h2 : uncurry cv = fst Δ[1] (Δ[0] : SSet.{u}) ≫ arrowVertexEquiv X v := by
      have := uncurry_arrowVertexEquiv_symm (arrowVertexEquiv X v)
      rwa [Equiv.symm_apply_apply] at this
    rw [h2, ← Category.assoc] at h1
    have hL : LeanFormalizations.Quasicategories.leftCylinderEndpoint b (Δ[0] : SSet.{u}) ≫
        fst Δ[1] Δ[0] = stdSimplex.δ (1 - b) := by
      fin_cases b
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    rw [hL] at h1
    exact h1.symm.trans (SSet.const_comp v (arrowEndpoint X b))
  have hi : 1 - (1 - i) = i := by fin_cases i <;> rfl
  simpa only [hi] using hEnd (1 - i)

/-- Helper: endpoints of `curry ((β_ Interval K).hom ≫ F)` for `F : K ⊗ Interval ⟶ X`. -/
private theorem arrowEndpoint_curry_swap {K X : SSet.{u}} (F : K ⊗ Interval ⟶ X) (b : Fin 2) :
    curry ((β_ Interval K).hom ≫ F) ≫ arrowEndpoint X b =
      CartesianMonoidalCategory.lift (𝟙 K)
        (stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ F := by
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint b ((β_ Interval K).hom ≫ F),
    ← Category.assoc]
  rfl

/-- Helper: the two triangles of `Δ[1] ⊗ Δ[1]` share the same diagonal edge. -/
private theorem squareTriangle_middle_eq :
    stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 0 =
      stdSimplex.δ (1 : Fin 3) ≫ squareTriangle.{u} 1 := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

/-- Helper: `IsTruncatedMorphism k` is invariant under isomorphism in `ho(Fun(Δ¹, X))`. -/
private theorem isTruncatedMorphism_of_arrowHomotopyIso {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    {k : ℤ} {a b : (Ar X) _⦋0⦌}
    (iso : SSet.HomotopyCategory.mk a ≅ SSet.HomotopyCategory.mk b)
    (hb : IsTruncatedMorphism k (arrowVertexEdge b)) :
    IsTruncatedMorphism k (arrowVertexEdge a) := by
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  obtain ⟨e, he⟩ := SliceClassification.exists_homMk_eq iso.hom
  let f : Interval ⟶ Ar X := SSet.yonedaEquiv.symm e.edge
  have hfIso : IsIso (SSet.HomotopyCategory.homMk e) := by rw [he]; infer_instance
  have hfCart : IsCartesianEdge (arrowEndpoint X 1) f :=
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) e).1 hfIso).1
  have hLim : IsLimitDiagram (arrowCoherentSquare f) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram f).1 hfCart
  have hf0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
    have hEq := yonedaEquiv_δ_comp_eq_app f 1
    rw [show (1 : Fin 2) - 1 = 0 from rfl] at hEq
    rw [← hEq]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = a
    rw [e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hf1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
    have hEq := yonedaEquiv_δ_comp_eq_app f 0
    rw [show (1 : Fin 2) - 0 = 1 from rfl] at hEq
    rw [← hEq]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = b
    rw [e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hRes := hLim.isTruncatedMorphism_of_pullback (k := k) (hf1.symm ▸ hb)
  rwa [hf0] at hRes

/-- Helper: two colimit cones in `Ar X` over the same base diagram `d : K ⟶ Ar X` have isomorphic
apices in `ho(Ar X)` intertwining every radial edge `x → ∞`. -/
private theorem exists_iso_apex_of_colimitDiagrams_arrow {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (α β : simplicialRightCone K ⟶ Ar X)
    (hBase : simplicialRightConeDiagram.app K ≫ α = simplicialRightConeDiagram.app K ≫ β)
    (hα : IsColimitDiagram α) (hβ : IsColimitDiagram β) :
    let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
    ∃ _iso : SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α)) ≅
        SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β)),
      ∀ x : K _⦋0⦌,
        SliceClassification.IsCartesianHom (arrowEndpoint X 1)
          (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (rightConeRadialEdge K x ≫ α)))) ↔
        SliceClassification.IsCartesianHom (arrowEndpoint X 1)
          (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (rightConeRadialEdge K x ≫ β)))) := by
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  let p := simplicialRightConeDiagram.app K ≫ α
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let cα := (simplicialUndercategoryVertexEquiv p).symm ⟨α, rfl⟩
  let cβ := (simplicialUndercategoryVertexEquiv p).symm ⟨β, hBase.symm⟩
  have hIα : IsInfinityColimit p cα := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hα
  have hIβ : IsInfinityColimit p cβ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hβ
  obtain ⟨hInitα⟩ := (IsInfinityColimit.isHInitial hIα).isInitial_homotopyCategory
  obtain ⟨hInitβ⟩ := (IsInfinityColimit.isHInitial hIβ).isInitial_homotopyCategory
  let isoU : SSet.HomotopyCategory.mk cα ≅ SSet.HomotopyCategory.mk cβ :=
    hInitα.uniqueUpToIso hInitβ
  let π := simplicialUndercategoryProjection p
  have hProjVal (c : (simplicialUndercategory p) _⦋0⦌) :
      π.app (op ⦋0⦌) c =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ (simplicialUndercategoryVertexEquiv p c).val) := by
    have h1 : π.app (op ⦋0⦌) c = SSet.yonedaEquiv (SSet.yonedaEquiv.symm c ≫ π) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [h1, simplicialUndercategoryProjection_homEquiv]
    rfl
  have hπa : π.app (op ⦋0⦌) cα = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α) := by
    rw [hProjVal]; dsimp only [cα]; rw [Equiv.apply_symm_apply]
  have hπb : π.app (op ⦋0⦌) cβ = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β) := by
    rw [hProjVal]; dsimp only [cβ]; rw [Equiv.apply_symm_apply]
  let iso : SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hπa.symm) ≪≫
      (mapHomotopyCategory π).mapIso isoU ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hπb)
  refine ⟨iso, fun x ↦ ?_⟩
  -- Pick a coherent edge `E : Δ[1] ⟶ (Ar X)_{p/}` representing `isoU.hom`, yielding `θ : K ⋆ Δ[1] ⟶ Ar X`.
  obtain ⟨E, hE⟩ := SliceClassification.exists_homMk_eq isoU.hom
  let θ : simplicialJoin K Interval ⟶ Ar X :=
    (simplicialUndercategoryHomEquiv p Interval (SSet.yonedaEquiv.symm E.edge)).val
  have hθ₀ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ θ = α := by
    have h1 := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm E.edge)
    rw [E.δ_one_yonedaEquiv_symm] at h1
    have h2 : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm cα)).val = α := by
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv p) ⟨α, rfl⟩)
    exact h1.symm.trans h2
  have hθ₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ θ = β := by
    have h0 := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm E.edge)
    rw [E.δ_zero_yonedaEquiv_symm] at h0
    have h2 : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm cβ)).val = β := by
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv p) ⟨β, hBase.symm⟩)
    exact h0.symm.trans h2
  let τ : (Δ[2] : SSet.{u}) ⟶ Ar X :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 Interval) ≫ θ
  have hτ_face (b : Fin 2) :
      stdSimplex.δ b.succ ≫ τ =
        rightConeRadialEdge K x ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) ≫ θ := by
    have hD : stdSimplex.δ b.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b) := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hn := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ b)
      have hnat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b) ≫
          (simplicialJoinStdIso 0 1).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
            (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ b)) := by
        rw [CategoryTheory.Functor.map_id] at hn; exact hn
      rw [hnat, Iso.inv_hom_id_assoc]
      fin_cases b <;> exact congrArg stdSimplex.map (by decide)
    dsimp only [τ, rightConeRadialEdge]
    calc stdSimplex.δ b.succ ≫ (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 Interval) ≫ θ
        = (simplicialJoinStdIso 0 0).inv ≫
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ b) ≫
              simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 Interval)) ≫ θ := by
            rw [← Category.assoc, hD]; simp only [Category.assoc]
      _ = (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const x ×ₘ stdSimplex.δ b) ≫ θ := by
            rw [← simplicialJoinBifunctor.map_comp]
            congr 2
      _ = (simplicialJoinStdIso 0 0).inv ≫
            (simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 Δ[0]) ≫
              simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b)) ≫ θ := by
            rw [← simplicialJoinBifunctor.map_comp]
            congr 2
      _ = ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 Δ[0])) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ b) ≫ θ := by
            simp only [Category.assoc]
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = rightConeRadialEdge K x ≫ α := by
    have h := hτ_face 1
    simpa only [Fin.succ_one_eq_two, hθ₀] using h
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = rightConeRadialEdge K x ≫ β := by
    have h := hτ_face 0
    simpa only [Fin.succ_zero_eq_one, hθ₁] using h
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = simplicialJoinInr K Interval ≫ θ := by
    have hInr : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        simplicialJoinInr Δ[0] Interval := by
      apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [τ]
    rw [← Category.assoc, hInr, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  have hLastIso : IsIso (SSet.HomotopyCategory.homMk (E.map π)) := by
    change IsIso ((mapHomotopyCategory π).map (SSet.HomotopyCategory.homMk E))
    rw [hE]; infer_instance
  have hLastCart : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ τ) := by
    have hEdgeEq : SSet.yonedaEquiv.symm (E.map π).edge = simplicialJoinInr K Interval ≫ θ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.Edge.map_edge]
      have h1 := congrArg SSet.yonedaEquiv
        (simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm E.edge))
      rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    rw [hτ₀, ← hEdgeEq]
    exact ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) (E.map π)).1
      hLastIso).1
  have hIff := hp.isCartesianEdge_first_iff_long τ hLastCart
  rw [hτ₂, hτ₁] at hIff
  rw [SliceClassification.isCartesianHom_homMk_iff, SliceClassification.isCartesianHom_homMk_iff]
  simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hIff

/-- **HTT Theorem 6.4.4.5: `(4) ⇒ (5)`.** If the right-fibration classifier `𝒪_X^{(k)} → X`
preserves `w`-small limits, then colimit descent holds for `k`-truncated morphisms along every
`w`-small simplicial set `K`. -/
theorem hasSmallTruncatedDescent_of_rightFibrationClassifier {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {k : ℤ}
    (hLim : RightFibrationClassifierPreservesSmallLimits.{u, w} k X) :
    HasSmallTruncatedDescent.{u, w} k X := by
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (⊥_ SSet.{u})).1
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let pSub := truncatedArrowPullbackTarget k X
  let ιFull := (truncatedArrowFullSubcategory k X).ι
  let ιSub : (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶ Ar X :=
    (truncatedArrowPullbackSubcategory k X).ι ≫ ιFull
  have hpOp : leftFibrations (SSet.opFunctor.map pSub) :=
    (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_op_of_isRightFibration (isRightFibration_truncatedArrowPullbackTarget k hp))
  have hClass := smallLeftFibration_classification (SSet.opFunctor.map pSub) hpOp
  intro K _ α h₀ h₁ hCartBase hTruncBase
  let i := simplicialRightConeDiagram.app K
  let q := α ≫ arrowEndpoint X 1
  -- Step 1: Extract a homotopy inverse to section restriction over the colimit `q`.
  have hInv : HasSimplicialHomotopyInverse (sectionSpaceRestriction i pSub q) :=
    (isLimitDiagram_classifier_iff_sectionRestriction hp hClass q).1 (hLim K q h₁)
  obtain ⟨t, _, ⟨H⟩⟩ := hInv
  -- Lift `i ≫ α` into `𝒪_X^{(k)}`.
  have hRangeFull : SSet.Subcomplex.range (i ≫ α) ≤ truncatedArrowFullSubcategory k X := by
    refine range_le_fullSubcategory_of_vertices _ (i ≫ α) fun x ↦ ?_
    exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 (hTruncBase x)
  let f₀Full : K ⟶ (truncatedArrowFullSubcategory k X : SSet.{u}) :=
    SSet.Subcomplex.lift (i ≫ α) hRangeFull
  have hf₀Full_ι : f₀Full ≫ ιFull = i ≫ α := SSet.Subcomplex.lift_ι _ _
  have hRangeBase : SSet.Subcomplex.range f₀Full ≤ truncatedArrowPullbackSubcategory k X := by
    refine range_le_cartesianEdgeSubcomplex_of_edges f₀Full fun e ↦ ?_
    have hC := (isCartesianTransformation_iff_cartesianEdges _).1 hCartBase e
    exact (isCartesianEdge_truncatedArrowTarget_iff hp k _).2 (by
      rw [Category.assoc, hf₀Full_ι]; exact hC)
  let f₀ : K ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u}) :=
    SSet.Subcomplex.lift f₀Full hRangeBase
  have hf₀_ι : f₀ ≫ ιSub = i ≫ α := by
    dsimp only [ιSub]; rw [← Category.assoc, SSet.Subcomplex.lift_ι, hf₀Full_ι]
  have hf₀_p : f₀ ≫ pSub = i ≫ q := by
    change f₀ ≫ ιSub ≫ arrowEndpoint X 1 = i ≫ α ≫ arrowEndpoint X 1
    rw [← Category.assoc, hf₀_ι, Category.assoc]
  -- Apply the homotopy inverse `t` to obtain a section `f : K▷ ⟶ 𝒪_X^{(k)}` over `q`.
  let y₀ : (sectionSpace pSub (i ≫ q)) _⦋0⦌ :=
    (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q)).symm ⟨f₀, hf₀_p⟩
  let x₀ : (sectionSpace pSub q) _⦋0⦌ := t.app (op ⦋0⦌) y₀
  let f : simplicialRightCone K ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u}) :=
    (PointwiseKanExtension.strictSectionVertexEquiv pSub q x₀).val
  have hf_p : f ≫ pSub = q := (PointwiseKanExtension.strictSectionVertexEquiv pSub q x₀).property
  let β : simplicialRightCone K ⟶ Ar X := f ≫ ιSub
  have hβ_tgt : β ≫ arrowEndpoint X 1 = q := hf_p
  have hβ_cart : IsCartesianTransformation β :=
    (isCartesianTransformation_iff_cartesianEdges β).2 fun e ↦
      isCartesianEdge_of_map_pullbackSubcategory hp k f e
  have hβ_truncApex : IsTruncatedMorphism k
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β))) := by
    have hmem := (((truncatedArrowPullbackSubcategory k X).ι.app (op ⦋0⦌)
      (f.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K)))).property)
    have htr := (mem_fullSubcategory_obj_zero _ _).1 hmem
    have hEq : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β) =
        ιSub.app (op ⦋0⦌) (f.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K))) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1 (hEq.symm ▸ htr)
  have hβ₀ : IsColimitDiagram (β ≫ arrowEndpoint X 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hp
      (exists_isInfinityColimit_of_admits (fun d ↦ hColim d))).1 (hUniv K) β hβ_cart (hβ_tgt.symm ▸ h₁)
  -- Step 2: Evaluate the homotopy `H : t ≫ r ~ 𝟙` at `y₀` to get a vertexwise equivalence `i ≫ β ≃ i ≫ α`.
  let eSec : Interval ⟶ sectionSpace pSub (i ≫ q) :=
    CartesianMonoidalCategory.lift (SSet.const y₀) (𝟙 Interval) ≫ H.h
  have heSec0 : stdSimplex.δ (1 : Fin 2) ≫ eSec =
      SSet.const ((sectionSpaceRestriction i pSub q).app (op ⦋0⦌) x₀) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ CartesianMonoidalCategory.lift (SSet.const y₀) (𝟙 Interval) =
        SSet.const y₀ ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.comp_const]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    calc stdSimplex.δ (1 : Fin 2) ≫ eSec
        = (stdSimplex.δ (1 : Fin 2) ≫ CartesianMonoidalCategory.lift (SSet.const y₀) (𝟙 Interval)) ≫ H.h :=
          (Category.assoc _ _ _).symm
      _ = (SSet.const y₀ ≫ SSet.ι₀) ≫ H.h := congrArg (· ≫ H.h) h1
      _ = SSet.const y₀ ≫ (SSet.ι₀ ≫ H.h) := Category.assoc _ _ _
      _ = SSet.const y₀ ≫ (t ≫ sectionSpaceRestriction i pSub q) := congrArg (SSet.const y₀ ≫ ·) H.h₀
      _ = SSet.const ((sectionSpaceRestriction i pSub q).app (op ⦋0⦌) x₀) := by
          rw [SSet.const_comp]; rfl
  have heSec1 : stdSimplex.δ (0 : Fin 2) ≫ eSec = SSet.const y₀ := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ CartesianMonoidalCategory.lift (SSet.const y₀) (𝟙 Interval) =
        SSet.const y₀ ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.comp_const]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    calc stdSimplex.δ (0 : Fin 2) ≫ eSec
        = (stdSimplex.δ (0 : Fin 2) ≫ CartesianMonoidalCategory.lift (SSet.const y₀) (𝟙 Interval)) ≫ H.h :=
          (Category.assoc _ _ _).symm
      _ = (SSet.const y₀ ≫ SSet.ι₁) ≫ H.h := congrArg (· ≫ H.h) h0
      _ = SSet.const y₀ ≫ (SSet.ι₁ ≫ H.h) := Category.assoc _ _ _
      _ = SSet.const y₀ ≫ 𝟙 _ := congrArg (SSet.const y₀ ≫ ·) H.h₁
      _ = SSet.const y₀ := Category.comp_id _
  let hSub : K ⊗ Interval ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u}) :=
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pSub (i ≫ q) Interval eSec).val
  have hhSub_p : hSub ≫ pSub = fst K Interval ≫ i ≫ q :=
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pSub (i ≫ q) Interval eSec).property
  let hCur : K ⟶ (ihom Interval).obj (Ar X) := curry ((β_ Interval K).hom ≫ hSub ≫ ιSub)
  have hCur0 : hCur ≫ arrowEndpoint (Ar X) 0 = i ≫ β := by
    have h1 := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter
      pSub (i ≫ q) eSec (stdSimplex.δ (1 : Fin 2))
    rw [heSec0] at h1
    have h2 : (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q)
        ((sectionSpaceRestriction i pSub q).app (op ⦋0⦌) x₀)).val = i ≫ f :=
      PointwiseKanExtension.strictSectionVertexEquiv_restriction pSub q i x₀
    dsimp only [hCur]
    rw [arrowEndpoint_curry_swap]
    have hpt : CartesianMonoidalCategory.lift (𝟙 K)
        (stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        hSub = i ≫ f := by
      have hLift : CartesianMonoidalCategory.lift (𝟙 K)
            (stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
          CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
            (K ◁ stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;>
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [hLift, Category.assoc]
      have h3 : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ hSub =
          (sectionSpaceHomEquiv pSub (i ≫ q) Δ[0]
            (SSet.const ((sectionSpaceRestriction i pSub q).app (op ⦋0⦌) x₀))).val := h1.symm
      rw [h3]
      exact h2
    rw [← Category.assoc, hpt, Category.assoc]
  have hCur1 : hCur ≫ arrowEndpoint (Ar X) 1 = i ≫ α := by
    have h0 := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter
      pSub (i ≫ q) eSec (stdSimplex.δ (0 : Fin 2))
    rw [heSec1] at h0
    have h2 : (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y₀).val = f₀ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    dsimp only [hCur]
    rw [arrowEndpoint_curry_swap]
    have hpt : CartesianMonoidalCategory.lift (𝟙 K)
        (stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        hSub = f₀ := by
      have hLift : CartesianMonoidalCategory.lift (𝟙 K)
            (stdSimplex.isTerminalObj₀.from K ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
          CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
            (K ◁ stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;>
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [hLift, Category.assoc]
      have h3 : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ hSub =
          (sectionSpaceHomEquiv pSub (i ≫ q) Δ[0] (SSet.const y₀)).val := h0.symm
      rw [h3]
      exact h2
    rw [← Category.assoc, hpt, hf₀_ι]
  -- Every vertex `hCur(x)` is a Cartesian edge of `arrowEndpoint X 1` over a degenerate edge in `X`,
  -- hence an equivalence in `Ar X`!
  have hCurIso (x : K _⦋0⦌) :
      IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge (hCur.app (op ⦋0⦌) x))) := by
    let eX : Interval ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u}) :=
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Interval) ≫ hSub
    have heX_eq : arrowVertexEquiv (Ar X) (hCur.app (op ⦋0⦌) x) = eX ≫ ιSub := by
      have hU := uncurry_arrowVertexEquiv_symm (arrowVertexEquiv (Ar X) (hCur.app (op ⦋0⦌) x))
      rw [Equiv.symm_apply_apply] at hU
      have hS : (SSet.const (hCur.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ _) = SSet.const x ≫ hCur :=
        (SSet.const_comp x hCur).symm
      rw [hS, uncurry_natural_left, uncurry_curry] at hU
      have hPost := congrArg (CartesianMonoidalCategory.lift (𝟙 Interval)
        (stdSimplex.isTerminalObj₀.from Interval) ≫ ·) hU
      simp only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at hPost
      rw [← hPost]
      dsimp only [eX]; simp only [← Category.assoc]; congr 2
    have hCartE : IsCartesianEdge (arrowEndpoint X 1) (eX ≫ ιSub) := by
      have h := isCartesianEdge_of_map_pullbackSubcategory hp k eX (𝟙 Interval)
      simpa only [Category.id_comp] using h
    have hBaseDeg : (eX ≫ ιSub) ≫ arrowEndpoint X 1 =
        stdSimplex.isTerminalObj₀.from Interval ≫ SSet.const ((i ≫ q).app (op ⦋0⦌) x) := by
      change (eX ≫ pSub) = _
      dsimp only [eX]
      rw [Category.assoc, hhSub_p, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Interval)]
      rfl
    have hIsoBase : IsIso ((mapHomotopyCategory (arrowEndpoint X 1)).map
        (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (eX ≫ ιSub))))) := by
      have hDegIso : IsEquivalenceEdge ((eX ≫ ιSub) ≫ arrowEndpoint X 1) := by
        rw [hBaseDeg]; exact isEquivalenceEdge_degenerate _
      change IsIso (SSet.HomotopyCategory.homMk
        ((SSet.Edge.mk' (SSet.yonedaEquiv (eX ≫ ιSub))).map (arrowEndpoint X 1)))
      exact (isIso_homMk_of_edge_eq _ (SSet.Edge.mk' (SSet.yonedaEquiv ((eX ≫ ιSub) ≫ arrowEndpoint X 1)))
        (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl)).2 hDegIso
    have hIsoEX : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (eX ≫ ιSub)))) :=
      (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) _).2
        ⟨by simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hCartE, hIsoBase⟩
    exact (isIso_homMk_of_edge_eq (arrowVertexEdge (hCur.app (op ⦋0⦌) x))
      (SSet.Edge.mk' (SSet.yonedaEquiv (eX ≫ ιSub))) (by
        change SSet.yonedaEquiv (arrowVertexEquiv (Ar X) (hCur.app (op ⦋0⦌) x)) =
          SSet.yonedaEquiv (eX ≫ ιSub)
        rw [heX_eq])).2 hIsoEX
  -- Step 3: Form a colimit cone `cE : K▷ ⟶ Ar (Ar X)` extending `hCur`.
  have hArColim : ∀ d : K ⟶ Ar X, ∃ c : simplicialRightCone K ⟶ Ar X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := fun d ↦ by
    obtain ⟨c, hcBase, hcCol, _, _⟩ := exists_colimitDiagram_arrow (fun g ↦ hColim g) d
    exact ⟨c, hcBase, hcCol⟩
  obtain ⟨cE, hcEBase, _, hcE0, hcE1⟩ := exists_colimitDiagram_arrow hArColim hCur
  let β' := cE ≫ arrowEndpoint (Ar X) 0
  let α' := cE ≫ arrowEndpoint (Ar X) 1
  have hβ'Base : i ≫ β' = i ≫ β := by
    dsimp only [β']; rw [← Category.assoc, hcEBase, hCur0]
  have hα'Base : i ≫ α' = i ≫ α := by
    dsimp only [α']; rw [← Category.assoc, hcEBase, hCur1]
  have hApexIso : IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)))) :=
    isIso_apex_of_isColimitDiagram cE hcE0 hcE1 (fun x ↦ by
      have hx := hCurIso x
      rwa [← hcEBase] at hx)
  -- Compare `β` with `β'` and `α'` with `α` via initiality of colimit cones!
  have hβCol : IsColimitDiagram β :=
    (isColimitDiagram_arrow_iff (fun d ↦ hColim d) β).2 ⟨hβ₀, hβ_tgt.symm ▸ h₁⟩
  have hαCol : IsColimitDiagram α :=
    (isColimitDiagram_arrow_iff (fun d ↦ hColim d) α).2 ⟨h₀, h₁⟩
  obtain ⟨isoβ, hCartβ⟩ := exists_iso_apex_of_colimitDiagrams_arrow hp β β' hβ'Base.symm hβCol hcE0
  obtain ⟨isoα, hCartα⟩ := exists_iso_apex_of_colimitDiagrams_arrow hp α' α hα'Base hcE1 hαCol
  -- Build the apex isomorphism `β'(∞) ≅ α'(∞)` from `hApexIso`.
  let eApex := arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE))
  have heApex_src : (arrowEndpoint (Ar X) 0).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)) =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β') := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  have heApex_tgt : (arrowEndpoint (Ar X) 1).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)) =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α') := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  let isoApex : SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β')) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α')) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk heApex_src.symm) ≪≫
      asIso (SSet.HomotopyCategory.homMk eApex) ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk heApex_tgt)
  refine ⟨isCartesianTransformation_rightCone_of_radial hp α hCartBase fun x ↦ ?_, ?_⟩
  · -- Show radial edge `x → ∞` of `α` is Cartesian via `β → β' ≃ α' → α`.
    have hβx : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
        (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (rightConeRadialEdge K x ≫ β)))) := by
      rw [SliceClassification.isCartesianHom_homMk_iff]
      simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using
        (isCartesianTransformation_iff_cartesianEdges β).1 hβ_cart (rightConeRadialEdge K x)
    have hβ'x := (hCartβ x).1 hβx
    -- Restrict `cE : K▷ ⟶ Ar (Ar X)` to the radial edge `x → ∞` to get a square in `Ar X` whose
    -- left and right vertical edges are isomorphisms in `ho(Ar X)`!
    let sq : Interval ⊗ Interval ⟶ Ar X :=
      HigherToposTheory.asCylinder (rightConeRadialEdge K x ≫ cE)
    -- In `ho(Ar X)`, `top ≫ right = left ≫ bottom`, where `left`, `right` are isos and `top` is Cartesian!
    have hα'x : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
        (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (rightConeRadialEdge K x ≫ α')))) := by
      have hTop : SliceClassification.IsCartesianHom (arrowEndpoint X 1)
          (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (squareTop ≫ sq)))) := by
        have hEq : squareTop ≫ sq = rightConeRadialEdge K x ≫ β' := by
          dsimp only [sq, β', squareTop]
          exact (DisjointCoproductPullback.cylinder_horizontal 0 _).trans (Category.assoc _ _ _)
        rwa [hEq]
      have hLeftIso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (squareLeft ≫ sq)))) := by
        have hEq : squareLeft ≫ sq = arrowVertexEquiv (Ar X) (hCur.app (op ⦋0⦌) x) := by
          dsimp only [sq, squareLeft]
          rw [DisjointCoproductPullback.cylinder_vertical 0 _, ← Category.assoc,
            show stdSimplex.δ (Fin.rev 0) ≫ rightConeRadialEdge K x = SSet.const x ≫ i from by
              have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
                  simplicialJoinInl Δ[0] Δ[0] := by
                apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
                exact congrArg stdSimplex.map (by decide)
              change stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K x = _
              rw [rightConeRadialEdge, ← Category.assoc, hInl, simplicialJoinInl_naturality]; rfl,
            Category.assoc, hcEBase, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        exact (isIso_homMk_of_edge_eq _ (arrowVertexEdge (hCur.app (op ⦋0⦌) x)) (by
          change SSet.yonedaEquiv (squareLeft ≫ sq) = SSet.yonedaEquiv (arrowVertexEquiv (Ar X) _)
          rw [hEq])).2 (hCurIso x)
      have hRightIso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (squareRight ≫ sq)))) := by
        have hEq : squareRight ≫ sq =
            arrowVertexEquiv (Ar X) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)) := by
          dsimp only [sq, squareRight]
          rw [DisjointCoproductPullback.cylinder_vertical 1 _, ← Category.assoc,
            show stdSimplex.δ (Fin.rev 1) ≫ rightConeRadialEdge K x = simplicialRightConePoint.app K from by
              have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
                  simplicialJoinInr Δ[0] Δ[0] := by
                apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
                exact congrArg stdSimplex.map (by decide)
              change stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K x = _
              rw [rightConeRadialEdge, ← Category.assoc, hInr, simplicialJoinInr_naturality,
                Category.id_comp]; rfl]
        exact (isIso_homMk_of_edge_eq _ (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE))) (by
          change SSet.yonedaEquiv (squareRight ≫ sq) = SSet.yonedaEquiv (arrowVertexEquiv (Ar X) _)
          rw [hEq])).2 hApexIso
      have hTopCart : IsCartesianEdge (arrowEndpoint X 1) (squareTop ≫ sq) := by
        rw [SliceClassification.isCartesianHom_homMk_iff] at hTop
        simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hTop
      have hRightCart : IsCartesianEdge (arrowEndpoint X 1) (squareRight ≫ sq) := by
        have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) _).1 hRightIso).1
        simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using h
      have hDiag : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 ≫ sq) := by
        exact (hp.isCartesianEdge_first_iff_long (squareTriangle 1 ≫ sq) (by
          rw [← Category.assoc, DisjointCoproductPullback.squareTriangle_last_one]; exact hRightCart)).1 (by
          rw [← Category.assoc, DisjointCoproductPullback.squareTriangle_first_one]; exact hTopCart)
      -- In `ho(Ar X)`, `left ≫ bottom = diag` where `left` is an iso and `diag` is Cartesian,
      -- so `bottom = inv left ≫ diag` is Cartesian by `IsCartesianHom.comp_iff`!
      have hBotCart : IsCartesianEdge (arrowEndpoint X 1) (squareBottom ≫ sq) := by
        let σ0 := SSet.yonedaEquiv (squareTriangle 0 ≫ sq)
        have hσ0_2 : (Ar X).δ 2 σ0 = SSet.yonedaEquiv (squareLeft ≫ sq) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
            DisjointCoproductPullback.squareTriangle_first_zero]; rfl
        have hσ0_0 : (Ar X).δ 0 σ0 = SSet.yonedaEquiv (squareBottom ≫ sq) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
            DisjointCoproductPullback.squareTriangle_last_zero]; rfl
        have hσ0_1 : (Ar X).δ 1 σ0 = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 ≫ sq) := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, squareTriangle_middle_eq]
        have hdd (i j : Fin 2) (h : i ≤ j) :
            (Ar X).δ i ((Ar X).δ j.succ σ0) = (Ar X).δ j ((Ar X).δ i.castSucc σ0) :=
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Ar X) h) σ0
        let eL : (Ar X).Edge ((Ar X).δ 1 ((Ar X).δ 2 σ0)) ((Ar X).δ 0 ((Ar X).δ 2 σ0)) := SSet.Edge.mk' _
        let eB : (Ar X).Edge ((Ar X).δ 0 ((Ar X).δ 2 σ0)) ((Ar X).δ 0 ((Ar X).δ 0 σ0)) :=
          SSet.Edge.mk ((Ar X).δ 0 σ0) (hdd 0 1 (by decide)).symm rfl
        let eD : (Ar X).Edge ((Ar X).δ 1 ((Ar X).δ 2 σ0)) ((Ar X).δ 0 ((Ar X).δ 0 σ0)) :=
          SSet.Edge.mk ((Ar X).δ 1 σ0) (hdd 1 1 (by decide)).symm (hdd 0 0 (by decide)).symm
        have hComp : SSet.HomotopyCategory.homMk eL ≫ SSet.HomotopyCategory.homMk eB =
            SSet.HomotopyCategory.homMk eD :=
          SSet.HomotopyCategory.homMk_comp_homMk
            (SSet.Edge.CompStruct.mk σ0 rfl rfl rfl : SSet.Edge.CompStruct eL eB eD)
        have : IsIso (SSet.HomotopyCategory.homMk eL) :=
          (isIso_homMk_of_edge_eq eL (SSet.Edge.mk' (SSet.yonedaEquiv (squareLeft ≫ sq))) hσ0_2).2 hLeftIso
        have hDCart : SliceClassification.IsCartesianHom (arrowEndpoint X 1) (SSet.HomotopyCategory.homMk eD) := by
          rw [SliceClassification.isCartesianHom_homMk_iff]
          change IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm ((Ar X).δ 1 σ0))
          rw [hσ0_1, Equiv.symm_apply_apply]; exact hDiag
        have hBCart : SliceClassification.IsCartesianHom (arrowEndpoint X 1) (SSet.HomotopyCategory.homMk eB) := by
          have hEq : SSet.HomotopyCategory.homMk eB =
              inv (SSet.HomotopyCategory.homMk eL) ≫ SSet.HomotopyCategory.homMk eD := by
            rw [← hComp, IsIso.inv_hom_id_assoc]
          rw [hEq]
          exact (SliceClassification.IsCartesianHom.comp_iff hDCart).2
            (SliceClassification.isCartesianHom_of_isIso inferInstance)
        rw [SliceClassification.isCartesianHom_homMk_iff] at hBCart
        change IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm ((Ar X).δ 0 σ0)) at hBCart
        rwa [hσ0_0, Equiv.symm_apply_apply] at hBCart
      have hBotEq : squareBottom ≫ sq = rightConeRadialEdge K x ≫ α' := by
        dsimp only [sq, α', squareBottom]
        exact (DisjointCoproductPullback.cylinder_horizontal 1 _).trans (Category.assoc _ _ _)
      rw [hBotEq] at hBotCart
      rw [SliceClassification.isCartesianHom_homMk_iff]
      simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hBotCart
    have hαx := (hCartα x).1 hα'x
    rw [SliceClassification.isCartesianHom_homMk_iff] at hαx
    simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hαx
  · -- Transfer `k`-truncatedness from `β(∞)` to `α(∞)` along `isoβ ≪≫ isoApex ≪≫ isoα`!
    exact isTruncatedMorphism_of_arrowHomotopyIso hp (isoβ ≪≫ isoApex ≪≫ isoα).symm hβ_truncApex

/-! #### Direction `(5) ⇒ (4)` -/

/-- Helper: given `f₀ : K ⟶ Ar X` over `i ≫ q` (with `q : K▷ ⟶ X` a colimit diagram), there exists
a colimit diagram `F : K▷ ⟶ Ar X` strictly extending `f₀` with exact target `F ≫ arrowEndpoint X 1 = q`. -/
private theorem exists_colimitDiagram_arrow_over {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (f₀ : K ⟶ Ar X) (hf₀ : f₀ ≫ arrowEndpoint X 1 = simplicialRightConeDiagram.app K ≫ q) :
    ∃ F : simplicialRightCone K ⟶ Ar X,
      simplicialRightConeDiagram.app K ≫ F = f₀ ∧
      F ≫ arrowEndpoint X 1 = q ∧
      IsColimitDiagram (F ≫ arrowEndpoint X 0) := by
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  have hpCat : SSet.categoricalFibrations (arrowEndpoint X 1) := hp.categoricalFibrations
  obtain ⟨F', hF'Base, hF'Col, hF'0, hF'1⟩ := exists_colimitDiagram_arrow hColim f₀
  let pX := f₀ ≫ arrowEndpoint X 1
  let π := simplicialUndercategoryPostcomp f₀ (arrowEndpoint X 1)
  have hπCat : SSet.categoricalFibrations π :=
    categoricalFibrations_simplicialUndercategoryPostcomp f₀ hpCat
  let : (simplicialUndercategory pX).Quasicategory := quasicategory_simplicialUndercategory pX
  let : (simplicialUndercategory f₀).Quasicategory := quasicategory_simplicialUndercategory f₀
  let cF' := (simplicialUndercategoryVertexEquiv f₀).symm ⟨F', hF'Base⟩
  let c₁ := π.app (op ⦋0⦌) cF'
  let c₂ := (simplicialUndercategoryVertexEquiv pX).symm ⟨q, hf₀.symm⟩
  have hI₁ : IsInfinityColimit pX c₁ := by
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    dsimp only [cF']; rw [Equiv.apply_symm_apply]; exact hF'1
  have hI₂ : IsInfinityColimit pX c₂ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hq
  obtain ⟨hInit₁⟩ := (IsInfinityColimit.isHInitial hI₁).isInitial_homotopyCategory
  obtain ⟨hInit₂⟩ := (IsInfinityColimit.isHInitial hI₂).isInitial_homotopyCategory
  obtain ⟨e, he₀, he₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
      (hInit₁.uniqueUpToIso hInit₂)
  have hsq : CommSq (SSet.const cF') SSet.coherentIso.sourceInclusion π e := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, he₀]⟩
  have : ∀ d, Mono (SSet.coherentIso.sourceInclusion.{u}.app d) := fun _ ↦
    (ConcreteCategory.mono_iff_injective_of_preservesPullback _).2
      fun _ _ _ ↦ stdSimplex.objEquiv.injective (by
        ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  have : Mono SSet.coherentIso.sourceInclusion.{u} := NatTrans.mono_of_mono_app _
  have : HasLiftingProperty SSet.coherentIso.sourceInclusion π :=
    hπCat _ ⟨MorphismProperty.monomorphisms.infer_property _, SSet.coherentIso.categoricalEquivalence_sourceInclusion⟩
  let eLift : SSet.coherentIso.{u} ⟶ simplicialUndercategory f₀ := hsq.lift
  let cF : (simplicialUndercategory f₀) _⦋0⦌ := eLift.app (op ⦋0⦌) SSet.coherentIso.x₁
  let F : simplicialRightCone K ⟶ Ar X := (simplicialUndercategoryVertexEquiv f₀ cF).val
  have hFBase : simplicialRightConeDiagram.app K ≫ F = f₀ :=
    (simplicialUndercategoryVertexEquiv f₀ cF).property
  have hFTgt : F ≫ arrowEndpoint X 1 = q := by
    have h1 := simplicialUndercategoryVertexEquiv_postcomp f₀ (arrowEndpoint X 1) cF
    have h2 : π.app (op ⦋0⦌) cF = c₂ := by
      have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hsq.fac_right (op ⦋0⦌))
        SSet.coherentIso.x₁
      exact hfac.trans he₁
    rw [h2] at h1
    dsimp only [c₂] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1.symm
  have hFCol : IsColimitDiagram F := by
    have hl₀ : eLift.app (op ⦋0⦌) SSet.coherentIso.x₀ = cF' := by
      have hv : SSet.yonedaEquiv SSet.coherentIso.sourceInclusion.{u} = SSet.coherentIso.x₀ := by
        rw [SSet.coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const]
      have h := congrArg SSet.yonedaEquiv hsq.fac_left
      rwa [SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const] at h
    let edge := SSet.coherentIso.hom.map eLift
    have : IsIso (SSet.HomotopyCategory.homMk edge) :=
      (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨SSet.coherentIso.invStructHom.map eLift⟩
    have hInitF' : SimplicialMap.IsHInitial (eLift.app (op ⦋0⦌) SSet.coherentIso.x₀) := by
      rw [hl₀]
      exact (isInfinityColimit_iff_isHInitial f₀ cF').1
        ((isInfinityColimit_iff_isColimitDiagram f₀ cF').2 (by
          dsimp only [cF']; rw [Equiv.apply_symm_apply]; exact hF'Col))
    have hInitF : SimplicialMap.IsHInitial cF :=
      (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
        (asIso (SSet.HomotopyCategory.homMk edge))).1 hInitF'
    exact (isInfinityColimit_iff_isColimitDiagram f₀ cF).1
      ((isInfinityColimit_iff_isHInitial f₀ cF).2 hInitF)
  exact ⟨F, hFBase, hFTgt, ((isColimitDiagram_arrow_iff hColim F).1 hFCol).1⟩

/-- Helper for Step 1 of `(5) ⇒ (4)`: characterization of pointwise relative left Kan extensions
and relative comma colimits in `𝒪_X^k → X` over a colimit diagram `q : K▷ → X`. -/
private theorem truncatedKanExtension_criteria {K X : SSet.{u}}
    [K.Quasicategory] [X.Quasicategory]
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hUniv : HasUniversalColimitsOfShape K X)
    {k : ℤ} (hDesc : HasTruncatedDescentOfShape k K X)
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q) :
    let P := PointwiseKanExtension.rightConeBaseObjects K
    let eB := PointwiseKanExtension.rightConeBaseIso K
    let i : K ⟶ simplicialRightCone K := simplicialJoinInl K (Δ[0] : SSet.{u})
    let iP := (fullSubcategory (simplicialRightCone K) P).ι
    let pFull := truncatedArrowTarget k X
    let pSub := truncatedArrowPullbackTarget k X
    let ιFull := (truncatedArrowFullSubcategory k X).ι
    let inc : (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶
        (truncatedArrowFullSubcategory k X : SSet.{u}) :=
      (truncatedArrowPullbackSubcategory k X).ι
    (∀ (f₀ : K ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u})),
      f₀ ≫ pSub = i ≫ q →
      PointwiseKanExtension.HasRelativeCommaColimits P (eB.inv ≫ f₀ ≫ inc) pFull q) ∧
    (∀ (F : simplicialRightCone K ⟶ (truncatedArrowFullSubcategory k X : SSet.{u})),
      F ≫ pFull = q →
      IsCartesianTransformation (i ≫ F ≫ ιFull) →
      (PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension P (iP ≫ F) pFull q F ↔
        SSet.Subcomplex.range F ≤ truncatedArrowPullbackSubcategory k X)) := by
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  let : (truncatedArrowFullSubcategory k X : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  let pFull := truncatedArrowTarget k X
  let pSub := truncatedArrowPullbackTarget k X
  let ιFull := (truncatedArrowFullSubcategory k X).ι
  let inc : (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶
      (truncatedArrowFullSubcategory k X : SSet.{u}) :=
    (truncatedArrowPullbackSubcategory k X).ι
  let ιSub : (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶ Ar X := inc ≫ ιFull
  have hinc_ι : inc ≫ ιFull = ιSub := rfl
  have hpFullCart := isCartesianFibration_truncatedArrowTarget k hUniv.1
  have : InnerFibration pFull := hpFullCart.innerFibration
  have : InnerFibration (stdSimplex.isTerminalObj₀.from X) :=
    ⟨(quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
      stdSimplex.isTerminalObj₀).1 inferInstance |>.1⟩
  let P := PointwiseKanExtension.rightConeBaseObjects K
  let eB := PointwiseKanExtension.rightConeBaseIso K
  let i : K ⟶ simplicialRightCone K := simplicialJoinInl K (Δ[0] : SSet.{u})
  let iP := (fullSubcategory (simplicialRightCone K) P).ι
  have hRelIff (F : simplicialRightCone K ⟶ (truncatedArrowFullSubcategory k X : SSet.{u}))
      (hFq : F ≫ pFull = q) :
      IsRelativeColimitDiagram pFull F ↔ IsColimitDiagram F := by
    have hqRel : IsRelativeColimitDiagram (stdSimplex.isTerminalObj₀.from X) (F ≫ pFull) := by
      rw [hFq, isRelativeColimitDiagram_stdSimplexZero_iff]; exact hq
    rw [isRelativeColimitDiagram_iff_comp pFull (stdSimplex.isTerminalObj₀.from X) hqRel]
    have hTerm : pFull ≫ stdSimplex.isTerminalObj₀.from X =
        stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm, isRelativeColimitDiagram_stdSimplexZero_iff]
  constructor
  · intro f₀ hf₀
    obtain ⟨F, hFBase, hFTgt, hF0⟩ := exists_colimitDiagram_arrow_over hUniv.1 hColim q hq (f₀ ≫ ιSub) (by
      rw [Category.assoc]; exact hf₀)
    have hFBase' : i ≫ F = f₀ ≫ ιSub := hFBase
    have hFCartBase : IsCartesianTransformation (i ≫ F) := by
      rw [hFBase']
      exact (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦
        isCartesianEdge_of_map_pullbackSubcategory hUniv.1 k f₀ e
    have hFTruncBase : ∀ x : K _⦋0⦌,
        IsTruncatedMorphism k (arrowVertexEdge ((i ≫ F).app (op ⦋0⦌) x)) := by
      intro x; rw [hFBase']
      exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1
        ((mem_fullSubcategory_obj_zero _ _).1 ((inc.app (op ⦋0⦌) (f₀.app (op ⦋0⦌) x)).property))
    obtain ⟨_, hFApex⟩ := hDesc F hF0 (hFTgt.symm ▸ hq) hFCartBase hFTruncBase
    have hFRange : SSet.Subcomplex.range F ≤ truncatedArrowFullSubcategory k X := by
      refine range_le_fullSubcategory_of_vertices _ F fun z ↦ ?_
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) z with ⟨x, rfl⟩ | ⟨a, rfl⟩
      · exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 (hFTruncBase x)
      · have ha : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
        rw [ha]
        have hEq : F.app (op ⦋0⦌) ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
            SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ F) := by
          rw [SSet.yonedaEquiv_comp]; rfl
        exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 (hEq.symm ▸ hFApex)
    let Fsub : simplicialRightCone K ⟶ (truncatedArrowFullSubcategory k X : SSet.{u}) :=
      SSet.Subcomplex.lift F hFRange
    have hFsub_ι : Fsub ≫ ιFull = F := SSet.Subcomplex.lift_ι _ _
    have hFsub_base : i ≫ Fsub = f₀ ≫ inc := by
      apply (cancel_mono ιFull).1
      rw [Category.assoc, hFsub_ι, Category.assoc, hinc_ι, hFBase']
    have hFsub_p : Fsub ≫ pFull = q := by
      change Fsub ≫ ιFull ≫ arrowEndpoint X 1 = q
      rw [← Category.assoc, hFsub_ι, hFTgt]
    have hFsub_col : IsColimitDiagram Fsub :=
      isColimitDiagram_of_fullSubcategory _ Fsub
        (hFsub_ι.symm ▸ (isColimitDiagram_arrow_iff hColim F).2 ⟨hF0, hFTgt.symm ▸ hq⟩)
    have hPW : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension P (eB.inv ≫ f₀ ≫ inc)
        pFull q Fsub :=
      (PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_rightCone_iff pFull (f₀ ≫ inc)
        q Fsub hFsub_base hFsub_p).2 ((hRelIff Fsub hFsub_p).2 hFsub_col)
    exact hPW.hasRelativeCommaColimits
  · intro F hFq hCartBase
    have hiP : iP ≫ F = eB.inv ≫ (i ≫ F) := by
      rw [← Category.assoc]
      exact congrArg (· ≫ F) (PointwiseKanExtension.rightConeBaseIso_inv_diagram K).symm
    rw [hiP, PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_rightCone_iff pFull
      (i ≫ F) q F rfl hFq, hRelIff F hFq]
    have hTruncBase : ∀ x : K _⦋0⦌,
        IsTruncatedMorphism k (arrowVertexEdge ((i ≫ F ≫ ιFull).app (op ⦋0⦌) x)) := fun x ↦
      (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).1
        ((mem_fullSubcategory_obj_zero _ _).1 ((i ≫ F).app (op ⦋0⦌) x).property)
    constructor
    · intro hFCol
      obtain ⟨G, hGBase, hGTgt, hG0⟩ := exists_colimitDiagram_arrow_over hUniv.1 hColim q hq
        (i ≫ F ≫ ιFull) (by rw [Category.assoc, Category.assoc]; exact congrArg (i ≫ ·) hFq)
      have hGBase' : i ≫ G = i ≫ F ≫ ιFull := hGBase
      have hGTruncBase : ∀ x : K _⦋0⦌,
          IsTruncatedMorphism k (arrowVertexEdge ((i ≫ G).app (op ⦋0⦌) x)) := fun x ↦ by
        rw [hGBase']; exact hTruncBase x
      obtain ⟨_, hGApex⟩ := hDesc G hG0 (hGTgt.symm ▸ hq) (hGBase'.symm ▸ hCartBase) hGTruncBase
      have hGRange : SSet.Subcomplex.range G ≤ truncatedArrowFullSubcategory k X := by
        refine range_le_fullSubcategory_of_vertices _ G fun z ↦ ?_
        rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) z with ⟨x, rfl⟩ | ⟨a, rfl⟩
        · exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 (hGTruncBase x)
        · have ha : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
            stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
          rw [ha]
          have hEq : G.app (op ⦋0⦌) ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌)
              (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
              SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ G) := by
            rw [SSet.yonedaEquiv_comp]; rfl
          exact (mem_truncatedMorphismClass_arrowVertexEquiv_iff k _).2 (hEq.symm ▸ hGApex)
      let Gsub : simplicialRightCone K ⟶ (truncatedArrowFullSubcategory k X : SSet.{u}) :=
        SSet.Subcomplex.lift G hGRange
      have hGsub_ι : Gsub ≫ ιFull = G := SSet.Subcomplex.lift_ι _ _
      have hGsub_base : i ≫ Gsub = i ≫ F := by
        apply (cancel_mono ιFull).1; rw [Category.assoc, hGsub_ι, hGBase', Category.assoc]
      have hGsub_col : IsColimitDiagram Gsub :=
        isColimitDiagram_of_fullSubcategory _ Gsub
          (hGsub_ι.symm ▸ (isColimitDiagram_arrow_iff hColim G).2 ⟨hG0, hGTgt.symm ▸ hq⟩)
      let cFsub := (simplicialUndercategoryVertexEquiv (i ≫ F)).symm ⟨F, rfl⟩
      let cGsub := (simplicialUndercategoryVertexEquiv (i ≫ F)).symm ⟨Gsub, hGsub_base⟩
      have hIsoSub : Nonempty (SSet.HomotopyCategory.mk cFsub ≅ SSet.HomotopyCategory.mk cGsub) := by
        let : (simplicialUndercategory (i ≫ F)).Quasicategory := quasicategory_simplicialUndercategory _
        obtain ⟨hI1⟩ := (IsInfinityColimit.isHInitial
          ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
            rw [show (simplicialUndercategoryVertexEquiv (i ≫ F) cFsub).val = F from
              congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
            exact hFCol))).isInitial_homotopyCategory
        obtain ⟨hI2⟩ := (IsInfinityColimit.isHInitial
          ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
            rw [show (simplicialUndercategoryVertexEquiv (i ≫ F) cGsub).val = Gsub from
              congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
            exact hGsub_col))).isInitial_homotopyCategory
        exact ⟨hI1.uniqueUpToIso hI2⟩
      obtain ⟨isoSub⟩ := hIsoSub
      let post := simplicialUndercategoryPostcomp (i ≫ F) ιFull
      have hFColAmb : IsColimitDiagram (F ≫ ιFull) := by
        have hIsoAmb : SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) cFsub) ≅
            SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) cGsub) :=
          (mapHomotopyCategory post).mapIso isoSub
        have hInitG : SimplicialMap.IsHInitial (post.app (op ⦋0⦌) cGsub) :=
          (isInfinityColimit_iff_isHInitial _ _).1
            ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by
              rw [simplicialUndercategoryVertexEquiv_postcomp]
              dsimp only [cGsub]; rw [Equiv.apply_symm_apply, hGsub_ι]
              exact (isColimitDiagram_arrow_iff hColim G).2 ⟨hG0, hGTgt.symm ▸ hq⟩))
        have hInitF := (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso hIsoAmb).2 hInitG
        have h := (isInfinityColimit_iff_isColimitDiagram _ _).1
          ((isInfinityColimit_iff_isHInitial _ _).2 hInitF)
        rw [simplicialUndercategoryVertexEquiv_postcomp] at h
        dsimp only [cFsub] at h; rw [Equiv.apply_symm_apply] at h; exact h
      have hF0 : IsColimitDiagram ((F ≫ ιFull) ≫ arrowEndpoint X 0) :=
        ((isColimitDiagram_arrow_iff hColim (F ≫ ιFull)).1 hFColAmb).1
      obtain ⟨hFCart, _⟩ := hDesc (F ≫ ιFull) hF0 (by rw [Category.assoc]; exact hFq.symm ▸ hq)
        (by rw [← Category.assoc]; exact hCartBase) (fun x ↦ by
          rw [← Category.assoc]; exact hTruncBase x)
      exact range_le_cartesianEdgeSubcomplex_of_edges F fun e ↦
        (isCartesianEdge_truncatedArrowTarget_iff hUniv.1 k _).2 (by
          rw [Category.assoc]
          exact (isCartesianTransformation_iff_cartesianEdges _).1 hFCart e)
    · intro hRange
      have hFCart : IsCartesianTransformation (F ≫ ιFull) :=
        (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ by
          have hC := (mem_cartesianEdgeSubcomplex_iff _).1 (hRange _ ⟨SSet.yonedaEquiv e, rfl⟩) (𝟙 _)
          rw [Category.id_comp] at hC
          have hEq : SSet.yonedaEquiv.symm (F.app (op ⦋1⦌) (SSet.yonedaEquiv e)) = e ≫ F := by
            apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          rw [hEq] at hC
          have hRes := (isCartesianEdge_truncatedArrowTarget_iff hUniv.1 k _).1 hC
          simpa only [Category.assoc] using hRes
      have hF0 : IsColimitDiagram ((F ≫ ιFull) ≫ arrowEndpoint X 0) :=
        (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1
          (exists_isInfinityColimit_of_admits hColim)).1 hUniv (F ≫ ιFull) hFCart
          (by rw [Category.assoc]; exact hFq.symm ▸ hq)
      exact isColimitDiagram_of_fullSubcategory _ F
        ((isColimitDiagram_arrow_iff hColim (F ≫ ιFull)).2 ⟨hF0, by
          rw [Category.assoc]; exact hFq.symm ▸ hq⟩)

set_option maxHeartbeats 600000 in
/-- **Step 1 of `(5) ⇒ (4)`.** For any quasicategory shape `K` satisfying `HasTruncatedDescentOfShape`,
`HasUniversalColimitsOfShape`, and admitting `K`-colimits, restricting sections of the right
fibration `𝒪_X^{(k)} → X` along `K ↪ K▷` over a colimit diagram `q : K▷ → X` is a trivial Kan
fibration (via HTT Proposition 4.3.2.15 + Example 4.3.2.4 + Proposition 4.3.1.5(2)). -/
private theorem trivialKanFibrations_truncatedSectionRestriction {K X : SSet.{u}}
    [K.Quasicategory] [X.Quasicategory]
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hUniv : HasUniversalColimitsOfShape K X)
    {k : ℤ} (hDesc : HasTruncatedDescentOfShape k K X)
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q) :
    trivialKanFibrations
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K)
        (truncatedArrowPullbackTarget k X) q) := by
  let : (Ar X).Quasicategory := functorSimplicialSet_quasicategory Interval X
  let : (truncatedArrowFullSubcategory k X : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  let pFull := truncatedArrowTarget k X
  let pSub := truncatedArrowPullbackTarget k X
  let ιFull := (truncatedArrowFullSubcategory k X).ι
  let inc : (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶
      (truncatedArrowFullSubcategory k X : SSet.{u}) :=
    (truncatedArrowPullbackSubcategory k X).ι
  let ιSub : (truncatedArrowPullbackSubcategory k X : SSet.{u}) ⟶ Ar X := inc ≫ ιFull
  have hinc_ι : inc ≫ ιFull = ιSub := rfl
  have hinc_p : inc ≫ pFull = pSub := rfl
  have hpFullCart := isCartesianFibration_truncatedArrowTarget k hUniv.1
  have hpFullCat : SSet.categoricalFibrations pFull := hpFullCart.categoricalFibrations
  let P := PointwiseKanExtension.rightConeBaseObjects K
  let eB := PointwiseKanExtension.rightConeBaseIso K
  let i : K ⟶ simplicialJoin K (Δ[0] : SSet.{u}) := simplicialJoinInl K (Δ[0] : SSet.{u})
  let iP := (fullSubcategory (simplicialJoin K (Δ[0] : SSet.{u})) P).ι
  have hTrivKan := PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction P pFull q hpFullCat
  obtain ⟨hMemComma, hPW_iff_cart⟩ := truncatedKanExtension_criteria hColim hUniv hDesc q hq
  -- Now prove `sectionSpaceRestriction i pSub q` is a pullback of `pointwiseRestriction P pFull q`!
  let toFull : sectionSpace pSub q ⟶ sectionSpace pFull q :=
    sectionSpacePostcompose pSub pFull inc hinc_p q
  let toFullBase : sectionSpace pSub (i ≫ q) ⟶ sectionSpace pFull (iP ≫ q) :=
    sectionSpacePostcompose pSub pFull inc hinc_p (i ≫ q) ≫
      sectionSpaceRestrictTo pFull eB.inv (by
        rw [← Category.assoc]
        exact congrArg (· ≫ q) (PointwiseKanExtension.rightConeBaseIso_inv_diagram K))
  have hToFull_vert (x : (sectionSpace pSub q) _⦋0⦌) :
      (PointwiseKanExtension.strictSectionVertexEquiv pFull q (toFull.app (op ⦋0⦌) x)).val =
        (PointwiseKanExtension.strictSectionVertexEquiv pSub q x).val ≫ inc := by
    have h1 : SSet.yonedaEquiv.symm (toFull.app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm x ≫ toFull := by
      apply SSet.yonedaEquiv.injective; simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change PointwiseKanExtension.pointProdSection _ ≫
        (sectionSpaceHomEquiv pFull q Δ[0] (SSet.yonedaEquiv.symm (toFull.app (op ⦋0⦌) x))).val =
      (PointwiseKanExtension.pointProdSection _ ≫
        (sectionSpaceHomEquiv pSub q Δ[0] (SSet.yonedaEquiv.symm x)).val) ≫ inc
    rw [h1, sectionSpaceHomEquiv_comp_postcompose, Category.assoc]
  have hToFullBase_vert (y : (sectionSpace pSub (i ≫ q)) _⦋0⦌) :
      (PointwiseKanExtension.strictSectionVertexEquiv pFull (iP ≫ q) (toFullBase.app (op ⦋0⦌) y)).val =
        eB.inv ≫ (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y).val ≫ inc := by
    have h1 : SSet.yonedaEquiv.symm (toFullBase.app (op ⦋0⦌) y) =
        (SSet.yonedaEquiv.symm y ≫ sectionSpacePostcompose pSub pFull inc hinc_p (i ≫ q)) ≫
          sectionSpaceRestrictTo pFull eB.inv (by
            rw [← Category.assoc]
            exact congrArg (· ≫ q) (PointwiseKanExtension.rightConeBaseIso_inv_diagram K)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Category.assoc]
      change toFullBase.app (op ⦋0⦌) y = SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ toFullBase)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change PointwiseKanExtension.pointProdSection _ ≫
        (sectionSpaceHomEquiv pFull (iP ≫ q) Δ[0] (SSet.yonedaEquiv.symm (toFullBase.app (op ⦋0⦌) y))).val =
      eB.inv ≫ (PointwiseKanExtension.pointProdSection _ ≫
        (sectionSpaceHomEquiv pSub (i ≫ q) Δ[0] (SSet.yonedaEquiv.symm y)).val) ≫ inc
    rw [h1, sectionSpaceHomEquiv_restrictTo, sectionSpaceHomEquiv_comp_postcompose]
    simp only [← Category.assoc]
    congr 2
  have hRangePW : SSet.Subcomplex.range toFull ≤ PointwiseKanExtension.pointwiseExtensions P pFull q := by
    refine range_le_fullSubcategory_of_vertices _ toFull fun x ↦ ?_
    let f := (PointwiseKanExtension.strictSectionVertexEquiv pSub q x).val
    have hf_p := (PointwiseKanExtension.strictSectionVertexEquiv pSub q x).property
    refine (mem_fullSubcategory_obj_zero _ _).1
      ((PointwiseKanExtension.mem_pointwiseExtensions_vertex P pFull q _).2 ?_)
    have hPW_f : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension P (iP ≫ f ≫ inc) pFull q (f ≫ inc) := by
      refine (hPW_iff_cart (f ≫ inc) (by rw [Category.assoc, hinc_p]; exact hf_p) ?_).2 ?_
      · rw [Category.assoc, hinc_ι]
        exact (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ by
          simpa only [Category.assoc] using isCartesianEdge_of_map_pullbackSubcategory hUniv.1 k f (e ≫ i)
      · rintro d _ ⟨z, rfl⟩; exact (f.app d z).property
    have hxEq := hToFull_vert x
    exact hxEq.symm ▸ hPW_f
  have hRangeComma : SSet.Subcomplex.range toFullBase ≤
      PointwiseKanExtension.commaColimitDiagrams P pFull q := by
    refine range_le_fullSubcategory_of_vertices _ toFullBase fun y ↦ ?_
    let f₀ := (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y).val
    have hf₀_p := (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y).property
    refine (mem_fullSubcategory_obj_zero _ _).1
      ((PointwiseKanExtension.mem_commaColimitDiagrams_vertex P pFull q _).2 ?_)
    have hyEq := hToFullBase_vert y
    change PointwiseKanExtension.HasRelativeCommaColimits P
      (PointwiseKanExtension.strictSectionVertexEquiv pFull (iP ≫ q) (toFullBase.app (op ⦋0⦌) y)).val pFull q
    rw [hyEq]
    exact hMemComma f₀ hf₀_p
  let topMap : sectionSpace pSub q ⟶ (PointwiseKanExtension.pointwiseExtensions P pFull q : SSet.{u}) :=
    SSet.Subcomplex.lift toFull hRangePW
  let botMap : sectionSpace pSub (i ≫ q) ⟶
      (PointwiseKanExtension.commaColimitDiagrams P pFull q : SSet.{u}) :=
    SSet.Subcomplex.lift toFullBase hRangeComma
  have hComm : sectionSpaceRestriction i pSub q ≫ botMap =
      topMap ≫ PointwiseKanExtension.pointwiseRestriction P pFull q := by
    apply (cancel_mono (PointwiseKanExtension.commaColimitDiagrams P pFull q).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc,
      PointwiseKanExtension.pointwiseRestriction_ι, SSet.Subcomplex.lift_ι_assoc]
    apply (sectionSpaceHomEquiv pFull (iP ≫ q) _).injective; apply Subtype.ext
    have hL : sectionSpaceRestriction i pSub q ≫ toFullBase =
        (sectionSpaceRestriction i pSub q ≫ sectionSpacePostcompose pSub pFull inc hinc_p (i ≫ q)) ≫
          sectionSpaceRestrictTo pFull eB.inv (by
            rw [← Category.assoc]
            exact congrArg (· ≫ q) (PointwiseKanExtension.rightConeBaseIso_inv_diagram K)) :=
      (Category.assoc _ _ _).symm
    rw [hL, sectionSpaceHomEquiv_restrictTo, sectionSpaceHomEquiv_comp_postcompose,
      sectionSpaceHomEquiv_comp_restriction]
    have hRest : (sectionSpaceHomEquiv pSub (i ≫ q) (sectionSpace pSub q)
        (sectionSpaceRestriction i pSub q)).val =
        (i ▷ sectionSpace pSub q) ≫ (sectionSpaceHomEquiv pSub q (sectionSpace pSub q) (𝟙 _)).val := by
      have h := sectionSpaceHomEquiv_comp_restriction pSub q i (𝟙 (sectionSpace pSub q))
      rwa [Category.id_comp] at h
    have hTo : (sectionSpaceHomEquiv pFull q (sectionSpace pSub q) toFull).val =
        (sectionSpaceHomEquiv pSub q (sectionSpace pSub q) (𝟙 _)).val ≫ inc := by
      have h := sectionSpaceHomEquiv_comp_postcompose pSub pFull inc hinc_p q (𝟙 (sectionSpace pSub q))
      rwa [Category.id_comp] at h
    calc eB.inv ▷ sectionSpace pSub q ≫
          (sectionSpaceHomEquiv pSub (i ≫ q) (sectionSpace pSub q) (sectionSpaceRestriction i pSub q)).val ≫ inc
        = (eB.inv ≫ i) ▷ sectionSpace pSub q ≫
            (sectionSpaceHomEquiv pSub q (sectionSpace pSub q) (𝟙 _)).val ≫ inc := by
            rw [hRest, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = iP ▷ sectionSpace pSub q ≫ (sectionSpaceHomEquiv pFull q (sectionSpace pSub q) toFull).val := by
            rw [hTo]
            exact congrArg (fun u ↦ u ▷ sectionSpace pSub q ≫ _) (PointwiseKanExtension.rightConeBaseIso_inv_diagram K)
  -- Verify the square is a pullback in `SSet`!
  have hPb : IsPullback topMap (sectionSpaceRestriction i pSub q)
      (PointwiseKanExtension.pointwiseRestriction P pFull q) botMap := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk topMap (sectionSpaceRestriction i pSub q) hComm.symm) fun s ↦ ?_)
    have hComm' : s.snd ≫ toFullBase = s.fst ≫ (PointwiseKanExtension.pointwiseExtensions P pFull q).ι ≫
        sectionSpaceRestriction iP pFull q := by
      have h1 := congrArg (· ≫ (PointwiseKanExtension.commaColimitDiagrams P pFull q).ι) s.condition.symm
      dsimp only [botMap, topMap] at h1
      simpa only [Category.assoc, SSet.Subcomplex.lift_ι,
        PointwiseKanExtension.pointwiseRestriction_ι] using h1
    let gFull : s.pt ⟶ sectionSpace pFull q :=
      s.fst ≫ (PointwiseKanExtension.pointwiseExtensions P pFull q).ι
    let Ffull : simplicialRightCone K ⊗ s.pt ⟶ (truncatedArrowFullSubcategory k X : SSet.{u}) :=
      (sectionSpaceHomEquiv pFull q s.pt gFull).val
    have hFfull_p : Ffull ≫ pFull = fst _ _ ≫ q :=
      (sectionSpaceHomEquiv pFull q s.pt gFull).property
    have hBaseFamily : (i ▷ s.pt) ≫ Ffull =
        (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).val ≫ inc := by
      have hEqL : s.snd ≫ toFullBase =
          (s.snd ≫ sectionSpacePostcompose pSub pFull inc hinc_p (i ≫ q)) ≫
            sectionSpaceRestrictTo pFull eB.inv (by
              rw [← Category.assoc]
              exact congrArg (· ≫ q) (PointwiseKanExtension.rightConeBaseIso_inv_diagram K)) :=
        (Category.assoc _ _ _).symm
      have h1 := congrArg (fun m ↦ (sectionSpaceHomEquiv pFull (iP ≫ q) s.pt m).val) (hEqL.symm.trans hComm')
      rw [sectionSpaceHomEquiv_restrictTo, sectionSpaceHomEquiv_comp_postcompose,
        ← Category.assoc s.fst, sectionSpaceHomEquiv_comp_restriction] at h1
      have h2 := congrArg ((eB.hom ▷ s.pt) ≫ ·) h1.symm
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        PointwiseKanExtension.rightConeBaseIso_hom_ι,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, eB.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp] at h2
      exact h2
    -- Key check: `Ffull` lands in `𝒪_X^{(k)}`!
    have hFfull_cart : SSet.Subcomplex.range Ffull ≤ truncatedArrowPullbackSubcategory k X := by
      refine range_le_cartesianEdgeSubcomplex_of_edges Ffull fun e ↦
        (isCartesianEdge_truncatedArrowTarget_iff hUniv.1 k _).2 ?_
      rw [Category.assoc]
      let eK : Interval ⟶ simplicialRightCone K := e ≫ fst _ _
      let eS : Interval ⟶ s.pt := e ≫ snd _ _
      have he : e = CartesianMonoidalCategory.lift eK eS := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [eK, eS]
      -- Factor `e = (eK, eS)` across the square `(eK ⊗ₘ eS) : Δ[1] ⊗ Δ[1] ⟶ K▷ ⊗ s.pt`!
      let sq : Interval ⊗ Interval ⟶ Ar X := (eK ⊗ₘ eS) ≫ Ffull ≫ ιFull
      have heEq : e ≫ Ffull ≫ ιFull = stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 ≫ sq := by
        have hDiag : e = stdSimplex.δ (1 : Fin 3) ≫ squareTriangle 1 ≫ (eK ⊗ₘ eS) := by
          rw [he]
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
              CartesianMonoidalCategory.lift_fst]
            rw [← Category.assoc, ← Category.assoc]
            conv_lhs => rw [← Category.id_comp eK]
            congr 1
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> (with_unfolding_all rfl)
          · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
              CartesianMonoidalCategory.lift_snd]
            rw [← Category.assoc, ← Category.assoc]
            conv_lhs => rw [← Category.id_comp eS]
            congr 1
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> (with_unfolding_all rfl)
        rw [hDiag]
        simp only [sq, Category.assoc]
      -- Helper: evaluating `Ffull` at a vertex `v : s.pt _⦋0⦌` yields `Fv` in `𝒪_X^{(k)}`.
      have hVertEq (v : s.pt _⦋0⦌) :
          CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone K))
            (stdSimplex.isTerminalObj₀.from (simplicialRightCone K) ≫ SSet.const v) ≫ Ffull =
          (PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).val := by
        rw [PointwiseKanExtension.strictSectionVertexEquiv_parameter pFull q gFull v,
          PointwiseKanExtension.sectionSpaceParameterFamily, ← Category.assoc]
        congr 1
      have hVertInSub (v : s.pt _⦋0⦌) :
          SSet.Subcomplex.range
            ((PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).val) ≤
            truncatedArrowPullbackSubcategory k X := by
        let x := gFull.app (op ⦋0⦌) v
        have hxPW := (PointwiseKanExtension.mem_pointwiseExtensions_vertex P pFull q x).1
          (s.fst.app (op ⦋0⦌) v).property
        let Fv := (PointwiseKanExtension.strictSectionVertexEquiv pFull q x).val
        have hFv_p := (PointwiseKanExtension.strictSectionVertexEquiv pFull q x).property
        have hFv_base : IsCartesianTransformation (i ≫ Fv ≫ ιFull) := by
          let y := s.snd.app (op ⦋0⦌) v
          have hBaseEq : i ≫ Fv = (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y).val ≫ inc := by
            have hc : toFullBase.app (op ⦋0⦌) y = (sectionSpaceRestriction iP pFull q).app (op ⦋0⦌) x :=
              ConcreteCategory.congr_hom (NatTrans.congr_app hComm' (op ⦋0⦌)) v
            calc i ≫ Fv
                = (eB.hom ≫ iP) ≫ Fv := congrArg (· ≫ Fv) (PointwiseKanExtension.rightConeBaseIso_hom_ι K).symm
              _ = eB.hom ≫ (iP ≫ Fv) := Category.assoc _ _ _
              _ = eB.hom ≫ (PointwiseKanExtension.strictSectionVertexEquiv pFull (iP ≫ q)
                    ((sectionSpaceRestriction iP pFull q).app (op ⦋0⦌) x)).val :=
                    congrArg (eB.hom ≫ ·) (PointwiseKanExtension.strictSectionVertexEquiv_restriction pFull q iP x).symm
              _ = eB.hom ≫ (PointwiseKanExtension.strictSectionVertexEquiv pFull (iP ≫ q)
                    (toFullBase.app (op ⦋0⦌) y)).val :=
                    congrArg (fun z ↦ eB.hom ≫ (PointwiseKanExtension.strictSectionVertexEquiv pFull (iP ≫ q) z).val) hc.symm
              _ = eB.hom ≫ (eB.inv ≫ (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y).val ≫ inc) :=
                    congrArg (eB.hom ≫ ·) (hToFullBase_vert y)
              _ = (PointwiseKanExtension.strictSectionVertexEquiv pSub (i ≫ q) y).val ≫ inc := by
                    rw [Iso.hom_inv_id_assoc]
          rw [← Category.assoc, hBaseEq, Category.assoc, hinc_ι]
          exact (isCartesianTransformation_iff_cartesianEdges _).2 fun u ↦
            isCartesianEdge_of_map_pullbackSubcategory hUniv.1 k _ u
        exact (hPW_iff_cart Fv hFv_p hFv_base).1 hxPW
      have hTopCart : IsCartesianEdge (arrowEndpoint X 1) (squareTop ≫ sq) := by
        let v₀ := eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
        have hEq : squareTop ≫ sq =
            (eK ≫ (PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v₀)).val) ≫ ιFull := by
          rw [← hVertEq v₀]
          dsimp only [sq]; simp only [← Category.assoc]; congr 2
          apply CartesianMonoidalCategory.hom_ext
          · simp [squareTop]
          · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
              CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp, squareTop,
              CartesianMonoidalCategory.lift_snd, SSet.comp_const]
            rfl
        rw [hEq]
        have hC := (mem_cartesianEdgeSubcomplex_iff _).1
          (hVertInSub v₀ _ ⟨SSet.yonedaEquiv eK, rfl⟩) (𝟙 _)
        rw [Category.id_comp] at hC
        have hEq2 : SSet.yonedaEquiv.symm ((PointwiseKanExtension.strictSectionVertexEquiv pFull q
            (gFull.app (op ⦋0⦌) v₀)).val.app (op ⦋1⦌) (SSet.yonedaEquiv eK)) =
            eK ≫ (PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v₀)).val := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact (SSet.yonedaEquiv_comp eK _).symm
        rw [hEq2] at hC
        exact (isCartesianEdge_truncatedArrowTarget_iff hUniv.1 k _).1 hC
      have hRightCart : IsCartesianEdge (arrowEndpoint X 1) (squareRight ≫ sq) := by
        let z₁ := eK.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
        rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) z₁ with ⟨x₁, hx₁⟩ | ⟨a₁, ha₁⟩
        · have hBaseEq : squareRight ≫ sq =
              (CartesianMonoidalCategory.lift (SSet.const x₁) eS ≫
                (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).val) ≫ ιSub := by
            rw [← hinc_ι, Category.assoc,
              ← Category.assoc (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).val inc ιFull,
              ← hBaseFamily]
            dsimp only [sq]; simp only [← Category.assoc]; congr 2
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
                CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.whiskerRight_fst,
                squareRight, SSet.const_comp]
              exact congrArg SSet.const hx₁.symm
            · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
                CartesianMonoidalCategory.lift_snd_assoc, squareRight, Category.id_comp]
              change eS = CartesianMonoidalCategory.lift (SSet.const x₁) eS ≫
                (i ▷ s.pt) ≫ snd (simplicialJoin K Δ[0]) s.pt
              rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
          rw [hBaseEq]
          have h := isCartesianEdge_of_map_pullbackSubcategory hUniv.1 k
            (CartesianMonoidalCategory.lift (SSet.const x₁) eS ≫
              (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).val) (𝟙 Interval)
          simpa only [Category.id_comp] using h
        · let cE : simplicialRightCone K ⟶ (ihom Interval).obj (Ar X) :=
            curry ((β_ Interval (simplicialRightCone K)).hom ≫
              (simplicialRightCone K ◁ eS) ≫ Ffull ≫ ιFull)
          have hcE_end (b : Fin 2) : IsColimitDiagram (cE ≫ arrowEndpoint (Ar X) b) := by
            let v := eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)
            have hEq : cE ≫ arrowEndpoint (Ar X) b =
                (PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).val ≫ ιFull := by
              dsimp only [cE]; rw [arrowEndpoint_curry_swap, ← hVertEq v]
              simp only [← Category.assoc]; congr 2
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
                rfl
            rw [hEq]
            have hR := hVertInSub v
            have hCartV : IsCartesianTransformation
                ((PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).val ≫ ιFull) :=
              (isCartesianTransformation_iff_cartesianEdges _).2 fun u ↦ by
                have hC := (mem_cartesianEdgeSubcomplex_iff _).1 (hR _ ⟨SSet.yonedaEquiv u, rfl⟩) (𝟙 _)
                rw [Category.id_comp] at hC
                have hEq2 : SSet.yonedaEquiv.symm ((PointwiseKanExtension.strictSectionVertexEquiv pFull q
                    (gFull.app (op ⦋0⦌) v)).val.app (op ⦋1⦌) (SSet.yonedaEquiv u)) =
                    u ≫ (PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).val := by
                  apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
                rw [hEq2] at hC
                have hRes := (isCartesianEdge_truncatedArrowTarget_iff hUniv.1 k _).1 hC
                simpa only [Category.assoc] using hRes
            have hTgtV : ((PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).val ≫
                ιFull) ≫ arrowEndpoint X 1 = q :=
              (PointwiseKanExtension.strictSectionVertexEquiv pFull q (gFull.app (op ⦋0⦌) v)).property
            have h0V := (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1
              (exists_isInfinityColimit_of_admits hColim)).1 hUniv _ hCartV (hTgtV.symm ▸ hq)
            exact (isColimitDiagram_arrow_iff hColim _).2 ⟨h0V, hTgtV.symm ▸ hq⟩
          have hcE_isoBase (x : K _⦋0⦌) :
              IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge ((i ≫ cE).app (op ⦋0⦌) x))) := by
            let eSub : Interval ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u}) :=
              CartesianMonoidalCategory.lift (SSet.const x) eS ≫
                (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).val
            have heEq : arrowVertexEquiv (Ar X) ((i ≫ cE).app (op ⦋0⦌) x) = eSub ≫ ιSub := by
              have hU := uncurry_arrowVertexEquiv_symm (arrowVertexEquiv (Ar X) ((i ≫ cE).app (op ⦋0⦌) x))
              rw [Equiv.symm_apply_apply] at hU
              have hS : (SSet.const ((i ≫ cE).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ _) =
                  SSet.const x ≫ i ≫ cE := by
                rw [SSet.const_comp]
              rw [hS, uncurry_natural_left, uncurry_natural_left] at hU
              have hUn : uncurry cE = (β_ Interval (simplicialRightCone K)).hom ≫
                  (simplicialRightCone K ◁ eS) ≫ Ffull ≫ ιFull := uncurry_curry _
              rw [hUn] at hU
              have hPost := congrArg (CartesianMonoidalCategory.lift (𝟙 Interval)
                (stdSimplex.isTerminalObj₀.from Interval) ≫ ·) hU
              simp only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at hPost
              rw [← hPost]
              dsimp only [eSub]
              rw [Category.assoc, ← hinc_ι,
                ← Category.assoc (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).val inc ιFull,
                ← hBaseFamily]
              simp only [← Category.assoc]; congr 2
            have hCartE : IsCartesianEdge (arrowEndpoint X 1) (eSub ≫ ιSub) := by
              have h := isCartesianEdge_of_map_pullbackSubcategory hUniv.1 k eSub (𝟙 Interval)
              simpa only [Category.id_comp] using h
            have hBaseDeg : (eSub ≫ ιSub) ≫ arrowEndpoint X 1 =
                stdSimplex.isTerminalObj₀.from Interval ≫ SSet.const ((i ≫ q).app (op ⦋0⦌) x) := by
              change eSub ≫ pSub = _
              dsimp only [eSub]
              rw [Category.assoc, (sectionSpaceHomEquiv pSub (i ≫ q) s.pt s.snd).property,
                CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
                ← SSet.comp_const (stdSimplex.isTerminalObj₀.from Interval)]
            have : InnerFibration (arrowEndpoint X 1) := hUniv.1.innerFibration
            have hIsoBase : IsIso ((mapHomotopyCategory (arrowEndpoint X 1)).map
                (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (eSub ≫ ιSub))))) := by
              have hDeg : IsEquivalenceEdge ((eSub ≫ ιSub) ≫ arrowEndpoint X 1) := by
                rw [hBaseDeg]; exact isEquivalenceEdge_degenerate _
              change IsIso (SSet.HomotopyCategory.homMk
                ((SSet.Edge.mk' (SSet.yonedaEquiv (eSub ≫ ιSub))).map (arrowEndpoint X 1)))
              exact (isIso_homMk_of_edge_eq _
                (SSet.Edge.mk' (SSet.yonedaEquiv ((eSub ≫ ιSub) ≫ arrowEndpoint X 1)))
                (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl)).2 hDeg
            have hIsoE : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (eSub ≫ ιSub)))) :=
              (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) _).2
                ⟨by simpa only [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using hCartE, hIsoBase⟩
            exact (isIso_homMk_of_edge_eq (arrowVertexEdge ((i ≫ cE).app (op ⦋0⦌) x))
              (SSet.Edge.mk' (SSet.yonedaEquiv (eSub ≫ ιSub))) (by
                change SSet.yonedaEquiv (arrowVertexEquiv (Ar X) ((i ≫ cE).app (op ⦋0⦌) x)) =
                  SSet.yonedaEquiv (eSub ≫ ιSub)
                rw [heEq])).2 hIsoE
          have hApexIso := isIso_apex_of_isColimitDiagram cE (hcE_end 0) (hcE_end 1) hcE_isoBase
          have hRightEq : squareRight ≫ sq =
              arrowVertexEquiv (Ar X) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)) := by
            have ha0 : a₁ = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
              stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
            have hU := uncurry_arrowVertexEquiv_symm
              (arrowVertexEquiv (Ar X) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)))
            rw [Equiv.symm_apply_apply] at hU
            have hS : (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE)) : (Δ[0] : SSet.{u}) ⟶ _) =
                simplicialRightConePoint.app K ≫ cE := by
              rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
            rw [hS, uncurry_natural_left, uncurry_curry] at hU
            have hPost := congrArg (CartesianMonoidalCategory.lift (𝟙 Interval)
              (stdSimplex.isTerminalObj₀.from Interval) ≫ ·) hU
            simp only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] at hPost
            rw [← hPost]
            dsimp only [sq]; simp only [← Category.assoc]; congr 2
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
                CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.braiding_hom_fst,
                CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd,
                CartesianMonoidalCategory.lift_snd_assoc, squareRight, SSet.const_comp]
              have hEqZ : SSet.const (eK.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
                  stdSimplex.isTerminalObj₀.from Interval ≫ simplicialRightConePoint.app K := by
                change SSet.const z₁ = _
                rw [← ha₁, ha0]
                calc SSet.const ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])))
                    = stdSimplex.isTerminalObj₀.from Interval ≫
                        (SSet.const ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌)
                          (SSet.yonedaEquiv (𝟙 Δ[0]))) : (Δ[0] : SSet.{u}) ⟶ _) :=
                      (SSet.comp_const _ _).symm
                  _ = stdSimplex.isTerminalObj₀.from Interval ≫ simplicialRightConePoint.app K :=
                      congrArg (stdSimplex.isTerminalObj₀.from Interval ≫ ·) (by
                        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl)
              exact hEqZ
            · simp [squareRight]
          rw [hRightEq]
          have : InnerFibration (arrowEndpoint X 1) := hUniv.1.innerFibration
          have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) _).1
            hApexIso).1
          change IsCartesianEdge (arrowEndpoint X 1)
            (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (arrowVertexEquiv (Ar X)
              (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cE))))) at h
          rwa [Equiv.symm_apply_apply] at h
      rw [heEq]
      exact (hUniv.1.isCartesianEdge_first_iff_long (squareTriangle 1 ≫ sq) (by
        rw [← Category.assoc, DisjointCoproductPullback.squareTriangle_last_one]; exact hRightCart)).1
        (by rw [← Category.assoc, DisjointCoproductPullback.squareTriangle_first_one]; exact hTopCart)
    let Fsub : simplicialRightCone K ⊗ s.pt ⟶ (truncatedArrowPullbackSubcategory k X : SSet.{u}) :=
      SSet.Subcomplex.lift Ffull hFfull_cart
    have hFsub_p : Fsub ≫ pSub = fst _ _ ≫ q := by
      change Fsub ≫ inc ≫ pFull = _
      rw [← Category.assoc, SSet.Subcomplex.lift_ι]; exact hFfull_p
    let l : s.pt ⟶ sectionSpace pSub q := (sectionSpaceHomEquiv pSub q s.pt).symm ⟨Fsub, hFsub_p⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · change l ≫ topMap = s.fst
      apply (cancel_mono (PointwiseKanExtension.pointwiseExtensions P pFull q).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      apply (sectionSpaceHomEquiv pFull q s.pt).injective; apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_postcompose]
      dsimp only [l]; rw [Equiv.apply_symm_apply, SSet.Subcomplex.lift_ι]
    · change l ≫ sectionSpaceRestriction i pSub q = s.snd
      apply (sectionSpaceHomEquiv pSub (i ≫ q) s.pt).injective; apply Subtype.ext
      apply (cancel_mono inc).1
      rw [sectionSpaceHomEquiv_comp_restriction]
      have hlVal : (sectionSpaceHomEquiv pSub q s.pt l).val = Fsub :=
        congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv pSub q s.pt) ⟨Fsub, hFsub_p⟩)
      exact (congrArg (fun u ↦ (i ▷ s.pt ≫ u) ≫ inc) hlVal).trans (by
        rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact hBaseFamily)
    · intro m hm1 _
      change m ≫ topMap = s.fst at hm1
      apply (sectionSpaceHomEquiv pSub q s.pt).injective; apply Subtype.ext
      apply (cancel_mono inc).1
      have hlVal : (sectionSpaceHomEquiv pSub q s.pt l).val = Fsub :=
        congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv pSub q s.pt) ⟨Fsub, hFsub_p⟩)
      rw [hlVal, SSet.Subcomplex.lift_ι]
      have h2 := congrArg (fun g ↦ (sectionSpaceHomEquiv pFull q s.pt
        (g ≫ (PointwiseKanExtension.pointwiseExtensions P pFull q).ι)).val) hm1
      dsimp only [topMap] at h2
      rw [Category.assoc, SSet.Subcomplex.lift_ι] at h2
      dsimp only [toFull] at h2
      rwa [sectionSpaceHomEquiv_comp_postcompose] at h2
  exact trivialKanFibrations.of_isPullback hPb hTrivKan

/-- Helper: canonical isomorphism `L.obj (X.op) ≅ (L.obj X).op`. -/
private def uliftOpIso (X : SSet.{u}) :
    UL.obj X.op ≅ (UL.obj X).op where
  hom := { app := fun _ ↦ TypeCat.ofHom fun x ↦ x, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom fun x ↦ x, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Helper: canonical isomorphism `L.obj X ≅ (L.obj X.op).op`. -/
private def uliftOpOpIso (X : SSet.{u}) :
    UL.obj X ≅ (UL.obj X.op).op :=
  (SSet.opFunctorCompOpFunctorIso.app (UL.obj X)).symm ≪≫
    SSet.opFunctor.mapIso (uliftOpIso X).symm

/-- Helper: canonical isomorphism `L.obj Λ[2, 0] ≅ Λ[2, 0]`. -/
private def uliftHorn20Iso :
    UL.obj (Λ[2, 0] : SSet.{u}) ≅ (Λ[2, 0] : SSet.{u + 1}) where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        ⟨(uliftStdIso.{u, u + 1} ⦋2⦌).hom.app d (ULift.up x.down.1), x.down.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        ULift.up ⟨((uliftStdIso.{u, u + 1} ⦋2⦌).inv.app d x.1).down, x.2⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Helper: canonical isomorphism `L.obj (nerve (Discrete B)) ≅ nerve (Discrete A)` given `A ≃ B`. -/
private def uliftDiscreteNerveIso {A : Type (u + 1)} {B : Type u} (e : A ≃ B) :
    UL.obj (nerve (Discrete B)) ≅ nerve (Discrete A) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        x.down ⋙ Discrete.functor (fun b ↦ Discrete.mk (e.symm b))
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        ULift.up (x ⋙ Discrete.functor (fun a ↦ Discrete.mk (e a)))
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Discrete.ext (e.apply_symm_apply _)
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Discrete.ext (e.symm_apply_apply _)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `oppositeCoconeDiagram` of a universe-lifted cocone matches the universe lift of
`oppositeCoconeDiagram`. -/
private theorem oppositeCoconeDiagram_ulift_shape (J : SSet.{u}) :
    (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (UL.obj J) ⦋0⦌).inv ≫
      SSet.opFunctor.map (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫
      (uliftOpIso (simplicialJoin J (Δ[0] : SSet.{u}))).inv ≫
      UL.map (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).hom ≫
      (liftLeftConeIso.{u, u + 1} J.op).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (uliftOpIso J).inv) := by
  let lhs := (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (UL.obj J) ⦋0⦌).inv ≫
      SSet.opFunctor.map (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫
      (uliftOpIso (simplicialJoin J (Δ[0] : SSet.{u}))).inv ≫
      UL.map (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).hom ≫
      (liftLeftConeIso.{u, u + 1} J.op).hom
  let rhs := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (uliftOpIso J).inv)
  have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (UL.obj J).op ≫ lhs =
      (uliftOpIso J).inv ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (UL.obj J.op) := by
    dsimp only [lhs]
    have hFixed := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed (UL.obj J) ⦋0⦌
    have hFixedInv : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (UL.obj J).op ≫
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (UL.obj J) ⦋0⦌).inv =
        SSet.opFunctor.map (simplicialJoinInl (UL.obj J) (Δ[0] : SSet.{u + 1})) := by
      change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (UL.obj J).op ≫ _ = _
      rw [← hFixed, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hFixedInv]
    have h1 : SSet.opFunctor.map (simplicialJoinInl (UL.obj J) (Δ[0] : SSet.{u + 1})) ≫
        SSet.opFunctor.map (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv =
        SSet.opFunctor.map (UL.map (simplicialJoinInl J (Δ[0] : SSet.{u}))) := by
      rw [← SSet.opFunctor.map_comp]
      congr 1
      apply (cancel_mono (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (uliftJoinStdIso_inl.{u, u + 1} J ⦋0⦌).symm
    rw [h1]
    have h2 : SSet.opFunctor.map (UL.map (simplicialJoinInl J (Δ[0] : SSet.{u}))) ≫
        (uliftOpIso (simplicialJoin J (Δ[0] : SSet.{u}))).inv =
        (uliftOpIso J).inv ≫ UL.map (SSet.opFunctor.map (simplicialJoinInl J (Δ[0] : SSet.{u}))) := rfl
    rw [h2, Category.assoc, Category.assoc, ← UL.map_comp_assoc]
    have hFixedJ : SSet.opFunctor.map (simplicialJoinInl J (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).hom =
        simplicialLeftConeDiagram.app J.op :=
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed J ⦋0⦌
    rw [hFixedJ, liftLeftConeIso_inclusion.{u, u + 1} J.op]
    rfl
  have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (UL.obj J).op ≫ lhs =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) (UL.obj J.op) := by
    have hFree (K : SSet.{u + 1}) :
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInr K Δ[0]) := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hF := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free K ⦋0⦌
      change _ = (stdSimplex.opIso ⦋0⦌).inv ≫
        (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom)
      rw [hF, Iso.inv_hom_id_assoc]
      rfl
    dsimp only [lhs]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hFree (UL.obj J)]
    simp only [Category.assoc]
    rw [← SSet.opFunctor.map_comp_assoc]
    have hInrLift : simplicialJoinInr (UL.obj J) (Δ[0] : SSet.{u + 1}) ≫
        (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ UL.map (simplicialJoinInr J (Δ[0] : SSet.{u})) := by
      apply (cancel_mono (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hInrHom : UL.map (simplicialJoinInr J (Δ[0] : SSet.{u})) ≫
          (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom =
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialJoinInr (UL.obj J) (Δ[0] : SSet.{u + 1}) := by
        rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
        change (SSet.uliftFunctor.{u + 1, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInr J Δ[0]) ≫
          (LeanFormalizations.Quasicategories.uliftJoinIso J Δ[0]).hom ≫ _ = _
        rw [← Category.assoc, LeanFormalizations.Quasicategories.uliftJoinIso_inr]
        exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso.{u, u + 1} ⦋0⦌).hom
      rw [hInrHom, Iso.inv_hom_id_assoc]
    have hNatInr : SSet.opFunctor.map (UL.map (simplicialJoinInr J (Δ[0] : SSet.{u}))) ≫
        (uliftOpIso (simplicialJoin J (Δ[0] : SSet.{u}))).inv =
        (uliftOpIso (Δ[0] : SSet.{u})).inv ≫ UL.map (SSet.opFunctor.map (simplicialJoinInr J (Δ[0] : SSet.{u}))) := rfl
    rw [hInrLift, SSet.opFunctor.map_comp, Category.assoc, ← Category.assoc (SSet.opFunctor.map (UL.map _)),
      hNatInr, Category.assoc]
    have hTerm : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (uliftOpIso Δ[0]).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ UL.map (stdSimplex.opIso ⦋0⦌).inv := by
      have hT : IsTerminal (UL.obj (Δ[0] : SSet.{u}).op) :=
        stdSimplex.isTerminalObj₀.ofIso
          ((uliftOpIso (Δ[0] : SSet.{u}) ≪≫
            SSet.opFunctor.mapIso (uliftStdIso.{u, u + 1} ⦋0⦌) ≪≫
            stdSimplex.opIso ⦋0⦌).symm)
      exact hT.hom_ext _ _
    rw [← Category.assoc (SSet.opFunctor.map _), ← Category.assoc (stdSimplex.opIso ⦋0⦌).inv, hTerm]
    simp only [Category.assoc, ← UL.map_comp_assoc]
    have hInl0 : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInr J (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).hom =
        simplicialJoinInl (Δ[0] : SSet.{u}) J.op := by
      change (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr J Δ[0]) ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).hom = _
      rw [LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free J ⦋0⦌,
        Iso.inv_hom_id_assoc]
      rfl
    rw [hInl0, liftLeftConeIso]
    change (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] J.op) ≫
        (LeanFormalizations.Quasicategories.uliftStdJoinIso ⦋0⦌ J.op).hom = _
    rw [LeanFormalizations.Quasicategories.uliftStdJoinIso_inl, Iso.inv_hom_id_assoc]
    rfl
  refine LeanFormalizations.Quasicategories.color_ext lhs rhs ?_ ?_
  · apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
    intro z
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) (UL.obj J).op z with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ _ ↦
        (a ≫ LeanFormalizations.Quasicategories.color _ _).app (op ⦋0⦌) v)
        (hInl.trans ((simplicialJoinInl_naturality (𝟙 _) (uliftOpIso J).inv).trans (Category.id_comp _)).symm)
    · exact congrArg (fun a : (UL.obj J).op ⟶ _ ↦
        (a ≫ LeanFormalizations.Quasicategories.color _ _).app (op ⦋0⦌) v)
        (hInr.trans (simplicialJoinInr_naturality (𝟙 _) (uliftOpIso J).inv).symm)
  · intro n a j ha
    have ha' : a ≫ LeanFormalizations.Quasicategories.color (Δ[0] : SSet.{u + 1}) (UL.obj J).op =
        LeanFormalizations.Quasicategories.endpoint Δ[n] j := by
      have hn : rhs ≫ LeanFormalizations.Quasicategories.color (Δ[0] : SSet.{u + 1}) (UL.obj J.op) =
          LeanFormalizations.Quasicategories.color (Δ[0] : SSet.{u + 1}) (UL.obj J).op :=
        LeanFormalizations.Quasicategories.simplicialJoinColor_naturality
          (𝟙 (Δ[0] : SSet.{u + 1})) (uliftOpIso J).inv
      rw [← hn]; exact ha
    fin_cases j
    · obtain ⟨x, rfl⟩ := LeanFormalizations.Quasicategories.pure_left a ha'
      change (x ≫ simplicialJoinInl _ _) ≫ lhs = (x ≫ simplicialJoinInl _ _) ≫ rhs
      rw [Category.assoc, Category.assoc, hInl, simplicialJoinInl_naturality, Category.id_comp]
    · obtain ⟨x, rfl⟩ := LeanFormalizations.Quasicategories.pure_right a ha'
      change (x ≫ simplicialJoinInr _ _) ≫ lhs = (x ≫ simplicialJoinInr _ _) ≫ rhs
      rw [Category.assoc, Category.assoc, hInr, simplicialJoinInr_naturality]

/-- Helper: `HasCardinalLT α (Order.succ (max ℵ₀ #K.N))` implies both `Small.{u} α` and
`Small.{w} α` whenever `K : SSet.{u}` is `w`-small. -/
private theorem small_of_hasCardinalLT_succ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    {α : Type (u + 1)} (hα : HasCardinalLT α (Order.succ (max ℵ₀ #(K.N)))) :
    Small.{u} α ∧ Small.{w} α := by
  have hKNw : Small.{w} K.N := by
    refine small_of_injective
      (f := fun x : K.N ↦ (⟨x.dim, x.simplex⟩ : Σ n : ℕ, K _⦋n⦌))
      (fun x y h ↦ (SSet.N.ext_iff x y).2 (by
        cases x with | mk nx sx =>
          cases y with | mk ny sy =>
            dsimp at h
            obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
            rw [heq_eq_eq] at h2
            exact congrArg SSet.S.mk h2))
  have hle : #α ≤ Cardinal.lift.{u + 1, u} (max ℵ₀ #(K.N)) := by
    have hlt : Cardinal.lift.{u, u + 1} #α < Cardinal.lift.{u + 1, u} (Order.succ (max ℵ₀ #(K.N))) := hα
    rw [Cardinal.lift_id'.{u, u + 1}, Cardinal.lift_succ] at hlt
    exact Order.le_of_lt_succ hlt
  have hsum : Cardinal.lift.{u + 1, u} (max ℵ₀ #(K.N)) ≤ #(ULift.{u + 1, u} (ULift.{u} ℕ ⊕ K.N)) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_sum, Cardinal.mk_uLift, Cardinal.mk_denumerable ℕ]
    refine Cardinal.lift_le.2 (max_le ?_ ?_)
    · rw [Cardinal.lift_aleph0]; exact le_add_right (Cardinal.lift_id'.{u, u} ℵ₀).symm.le
    · exact le_add_left (Cardinal.lift_id'.{u, u} #(K.N)).symm.le
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 (hle.trans hsum)
  refine ⟨small_of_injective (f := fun a ↦ (f a).down) (fun _ _ h ↦ f.injective (ULift.ext h)), ?_⟩
  have : Small.{w} (ULift.{u} ℕ ⊕ K.N) := inferInstance
  exact small_of_injective (f := fun a ↦ equivShrink.{w} (ULift.{u} ℕ ⊕ K.N) (f a).down)
    (fun _ _ h ↦ f.injective (ULift.ext ((equivShrink.{w} _).injective h)))

/-- Helper: if `M : SSet.{u + 1}` has `HasCardinalLT M.N (Order.succ (max ℵ₀ #K.N))` where
`K : SSet.{u}` is `w`-small, then `M` is both `u`-small and `w`-small. -/
private theorem small_sset_of_hasCardinalLT_succ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    {M : SSet.{u + 1}} (hM : HasCardinalLT M.N (Order.succ (max ℵ₀ #(K.N)))) :
    FunctorToTypes.Small.{u} M ∧ FunctorToTypes.Small.{w} M := by
  obtain ⟨hNu, hNw⟩ := small_of_hasCardinalLT_succ hM
  have hEmbed (d : SimplexCategoryᵒᵖ) :
      ∃ f : M.obj d → Σ m : ℕ, (d.unop ⟶ ⦋m⦌) × M.N, Function.Injective f := by
    choose m g _ y hy using fun x : M.obj d ↦ M.exists_nonDegenerate x
    refine ⟨fun x ↦ ⟨m x, g x, SSet.N.mk (y x).1 (y x).2⟩, fun x₁ x₂ h ↦ ?_⟩
    let decode : (Σ n : ℕ, (d.unop ⟶ ⦋n⦌) × M.N) → Option (M.obj d) :=
      fun t ↦ if hdim : t.2.2.dim = t.1 then some (M.map t.2.1.op (hdim ▸ t.2.2.simplex)) else none
    have hdec := congrArg decode h
    dsimp only [decode] at hdec
    have h1 : (SSet.N.mk (y x₁).1 (y x₁).2).dim = m x₁ := rfl
    have h2 : (SSet.N.mk (y x₂).1 (y x₂).2).dim = m x₂ := rfl
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hdec
    exact (hy x₁).trans ((Option.some.inj hdec).trans (hy x₂).symm)
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hEmbed d
    have : Small.{u} M.N := hNu
    have : Small.{u} (Σ m : ℕ, (d.unop ⟶ ⦋m⦌) × M.N) := inferInstance
    exact small_of_injective hf
  · obtain ⟨f, hf⟩ := hEmbed d
    have : Small.{w} M.N := hNw
    have : Small.{w} (Σ m : ℕ, (d.unop ⟶ ⦋m⦌) × M.N) := inferInstance
    exact small_of_injective hf

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Theorem 6.4.4.5: `(5) ⇒ (4)`.** Small-colimit descent for `k`-truncated morphisms
(together with `w`-small colimits and universal `w`-small colimits) implies that the right-fibration
classifier `truncatedRightFibrationClassifier k X` preserves all `w`-small limits. -/
theorem rightFibrationClassifierPreservesSmallLimits_of_smallTruncatedDescent
    {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {k : ℤ}
    (hDesc : HasSmallTruncatedDescent.{u, w} k X) :
    RightFibrationClassifierPreservesSmallLimits.{u, w} k X := by
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) :=
    small_initial (initialIsInitial (C := SSet.{u}))
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (⊥_ SSet.{u})).1
  let pSub := truncatedArrowPullbackTarget k X
  have hpOp : leftFibrations (SSet.opFunctor.map pSub) :=
    (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_op_of_isRightFibration (isRightFibration_truncatedArrowPullbackTarget k hp))
  have hClass := smallLeftFibration_classification (SSet.opFunctor.map pSub) hpOp
  let χ := truncatedRightFibrationClassifier k X
  let f : UL.obj X ⟶ spaces.{u}.op := (uliftOpOpIso X).hom ≫ SSet.opFunctor.map χ
  let : (UL.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  -- Helper: `IsColimitDiagram (IndAmbient.liftCone q ≫ f)` ↔ `IsLimitDiagram (qCone q)`.
  have hLiftCone_iff {J : SSet.{u}} (q : simplicialRightCone J ⟶ X) :
      IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} q ≫ f) ↔
        letI : IsIso (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) :=
          isIso_uliftLeftConeProjection_id J.op
        IsLimitDiagram
          (inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) ≫
            UL.map (oppositeCoconeDiagram q) ≫ χ) := by
    let : IsIso (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) :=
      isIso_uliftLeftConeProjection_id J.op
    rw [isColimitDiagram_iff_isLimitDiagram_opposite]
    let eSp := SSet.opFunctorCompOpFunctorIso.app spaces.{u}
    have hEq : oppositeCoconeDiagram (IndAmbient.liftCone.{u, u + 1} q ≫ f) ≫ eSp.hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (uliftOpIso J).inv) ≫
          inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) ≫
            UL.map (oppositeCoconeDiagram q) ≫ χ := by
      have hShape := oppositeCoconeDiagram_ulift_shape J
      have hLiftIso : (liftLeftConeIso.{u, u + 1} J.op).hom =
          uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op)) := by
        dsimp only [uliftLeftConeProjection]; rw [UL.map_id, Category.id_comp]
      rw [hLiftIso] at hShape
      have hShape' := congrArg (· ≫ inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op)))) hShape
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hShape'
      have hEq1 : (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (UL.obj J) ⦋0⦌).inv ≫
            SSet.opFunctor.map (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫
            (uliftOpIso (simplicialJoin J (Δ[0] : SSet.{u}))).inv =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (uliftOpIso J).inv) ≫
            inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) ≫
            UL.map (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).inv := by
        have h2 := congrArg (· ≫ UL.map (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).inv) hShape'
        simp only [Category.assoc, ← UL.map_comp, Iso.hom_inv_id, UL.map_id, Category.comp_id] at h2
        exact h2
      have hOpOp : SSet.opFunctor.map f ≫ eSp.hom = (uliftOpIso X).inv ≫ χ := by
        dsimp only [f, uliftOpOpIso, eSp]
        rw [SSet.opFunctor.map_comp, Category.assoc]
        have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality χ
        change (SSet.opFunctor.map (SSet.opFunctor.map χ)) ≫ eSp.hom =
          (SSet.opFunctorCompOpFunctorIso.app (UL.obj X.op)).hom ≫ χ at hNat
        rw [hNat, Iso.trans_hom, SSet.opFunctor.map_comp, Category.assoc]
        have hCancel : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (UL.obj X)).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map (uliftOpIso X).inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app (UL.obj X.op)).hom = (uliftOpIso X).inv := by
          have hNat2 := SSet.opFunctorCompOpFunctorIso.hom.naturality (uliftOpIso X).inv
          change SSet.opFunctor.map (SSet.opFunctor.map (uliftOpIso X).inv) ≫
            (SSet.opFunctorCompOpFunctorIso.app (UL.obj X.op)).hom =
            (SSet.opFunctorCompOpFunctorIso.app (UL.obj X).op).hom ≫ (uliftOpIso X).inv at hNat2
          rw [hNat2, ← Category.assoc]
          have hInv : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (UL.obj X)).inv ≫
              (SSet.opFunctorCompOpFunctorIso.app (UL.obj X).op).hom = 𝟙 _ := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
          rw [hInv, Category.id_comp]
        rw [← Category.assoc]
        exact congrArg (· ≫ χ) hCancel
      rw [oppositeCoconeDiagram_postcomp, Category.assoc, hOpOp, oppositeCoconeDiagram, IndAmbient.liftCone,
        SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
      have hNat : SSet.opFunctor.map (UL.map q) ≫ (uliftOpIso X).inv =
          (uliftOpIso (simplicialJoin J (Δ[0] : SSet.{u}))).inv ≫ UL.map (SSet.opFunctor.map q) := rfl
      rw [← Category.assoc (SSet.opFunctor.map (UL.map q)), hNat]
      calc (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (UL.obj J) ⦋0⦌).inv ≫
            SSet.opFunctor.map (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫
            ((uliftOpIso (simplicialJoin J Δ[0])).inv ≫ UL.map (SSet.opFunctor.map q)) ≫ χ
          = ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (UL.obj J) ⦋0⦌).inv ≫
              SSet.opFunctor.map (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).inv ≫
              (uliftOpIso (simplicialJoin J Δ[0])).inv) ≫
              UL.map (SSet.opFunctor.map q) ≫ χ := by simp only [Category.assoc]
        _ = (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (uliftOpIso J).inv) ≫
              inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) ≫
              UL.map (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso J ⦋0⦌).inv) ≫
              UL.map (SSet.opFunctor.map q) ≫ χ := by rw [hEq1]
        _ = simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (uliftOpIso J).inv) ≫
              inv (uliftLeftConeProjection.{u, u + 1} (𝟙 (simplicialLeftCone J.op))) ≫
              UL.map (oppositeCoconeDiagram q) ≫ χ := by
            simp only [Category.assoc, ← UL.map_comp_assoc]; rfl
    rw [HigherToposTheory.isLimitDiagram_iff_postcomp_iso _ eSp, hEq]
    exact (isLimitDiagram_iff_of_iso (uliftOpIso J).symm _).symm
  -- Step 1: `f` preserves pushouts (via `nerve SpanIdx ≅ Λ[2, 0]`)!
  have hfPush : PreservesPushouts f := by
    intro c hc
    have hHornSmall : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_finite
    have hSpanSmall : FunctorToTypes.Small.{w} (nerve SpanIdx.{u}) :=
      fun d ↦ small_of_injective ((nerveSpanIsoHorn20.{u}.app d).toEquiv.injective)
    let eHorn : UL.obj (Λ[2, 0] : SSet.{u}) ≅ (Λ[2, 0] : SSet.{u + 1}) := uliftHorn20Iso.{u}
    let d := IndAmbient.descendCone.{u, u + 1} (simplicialRightConeFunctor.map eHorn.hom ≫ c)
    have hdLift : IndAmbient.liftCone.{u, u + 1} d = simplicialRightConeFunctor.map eHorn.hom ≫ c :=
      IndAmbient.liftCone_descendCone _
    have hdCol : IsColimitDiagram d :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} d).1
        (hdLift.symm ▸ (isColimitDiagram_iff_of_iso eHorn c).1 hc)
    let eS := nerveSpanIsoHorn20.{u}
    let dSpan := simplicialRightConeFunctor.map eS.hom ≫ d
    have hdSpanCol : IsColimitDiagram dSpan := (isColimitDiagram_iff_of_iso eS d).1 hdCol
    have hTriv := trivialKanFibrations_truncatedSectionRestriction (fun g ↦ hColim g)
      (hUniv (nerve SpanIdx.{u})) (hDesc (nerve SpanIdx.{u})) dSpan hdSpanCol
    have hInvSpan : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialRightConeDiagram.app (nerve SpanIdx.{u})) pSub dSpan) :=
      hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (by rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hTriv)
    have hLimSpan := (isLimitDiagram_classifier_iff_sectionRestriction hp hClass dSpan).2 hInvSpan
    have hColSpan := (hLiftCone_iff dSpan).2 hLimSpan
    have hColHorn : IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} d ≫ f) := by
      have hIso : IndAmbient.liftCone.{u, u + 1} dSpan =
          simplicialRightConeFunctor.map (UL.map eS.hom) ≫ IndAmbient.liftCone.{u, u + 1} d :=
        (IndAmbient.liftCone_naturality eS.hom d).symm
      rw [hIso, Category.assoc] at hColSpan
      exact (isColimitDiagram_iff_of_iso (UL.mapIso eS) _).2 hColSpan
    rw [hdLift, Category.assoc] at hColHorn
    exact (isColimitDiagram_iff_of_iso eHorn (c ≫ f)).2 hColHorn
  -- Step 2: For any `w`-small `K : SSet.{u}`, apply HTT Prop. 4.4.2.7 at `κ = Order.succ (max ℵ₀ #K.N)`!
  intro K _ q hq
  let κ : Cardinal.{u} := Order.succ (max ℵ₀ #(K.N))
  have hκReg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hClosed : IsKappaClosed (UL.obj X) κ := by
    refine ⟨inferInstance, hκReg, fun {M} hM g ↦ ?_⟩
    obtain ⟨hMu, hMw⟩ := small_sset_of_hasCardinalLT_succ hM
    let e : UL.obj (FunctorToTypes.shrink.{u} M) ≅ M := IndAmbient.shrinkLiftIso.{u, u + 1} M
    have : FunctorToTypes.Small.{w} (FunctorToTypes.shrink.{u} M) :=
      fun d ↦ by
        have := hMw d
        exact small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
    obtain ⟨c, hcBase, hcCol⟩ := hColim ((fullyFaithfulSSetULift.{u, u + 1}).preimage (e.hom ≫ g))
    have hcLiftBase : simplicialRightConeDiagram.app (UL.obj (FunctorToTypes.shrink.{u} M)) ≫
        IndAmbient.liftCone.{u, u + 1} c = e.hom ≫ g :=
      (IndAmbient.liftCone_diagram.{u, u + 1} c).trans
        ((congrArg UL.map hcBase).trans (Functor.FullyFaithful.map_preimage _ _))
    let cM : simplicialRightCone M ⟶ UL.obj X :=
      simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c
    have hcMBase : simplicialRightConeDiagram.app M ≫ cM = g := by
      dsimp only [cM]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
        Category.assoc, hcLiftBase, e.inv_hom_id_assoc]
    refine ⟨(simplicialUndercategoryVertexEquiv g).symm ⟨cM, hcMBase⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hcCol)
  have hfCop : PreservesKappaSmallCoproducts f κ := by
    intro A hA g hg
    obtain ⟨hAu, hAw⟩ := small_of_hasCardinalLT_succ hA
    have : Small.{w} (Shrink.{u} A) :=
      small_of_injective (f := (equivShrink.{u} A).symm) (equivShrink.{u} A).symm.injective
    have : FunctorToTypes.Small.{w} (nerve (Discrete (Shrink.{u} A))) := small_discreteNerve
    let eDisc : UL.obj (nerve (Discrete (Shrink.{u} A))) ≅ nerve (Discrete A) :=
      uliftDiscreteNerveIso (equivShrink.{u} A)
    let d := IndAmbient.descendCone.{u, u + 1} (simplicialRightConeFunctor.map eDisc.hom ≫ g)
    have hdLift : IndAmbient.liftCone.{u, u + 1} d = simplicialRightConeFunctor.map eDisc.hom ≫ g :=
      IndAmbient.liftCone_descendCone _
    have hdCol : IsColimitDiagram d :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} d).1
        (hdLift.symm ▸ (isColimitDiagram_iff_of_iso eDisc g).1 hg)
    have hTriv := trivialKanFibrations_truncatedSectionRestriction (fun h ↦ hColim h)
      (hUniv (nerve (Discrete (Shrink.{u} A)))) (hDesc (nerve (Discrete (Shrink.{u} A)))) d hdCol
    have hInv := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (by rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hTriv)
    have hCol := (hLiftCone_iff d).2
      ((isLimitDiagram_classifier_iff_sectionRestriction hp hClass d).2 hInv)
    rw [hdLift, Category.assoc] at hCol
    exact (isColimitDiagram_iff_of_iso eDisc (g ≫ f)).2 hCol
  have hKSmall : HasCardinalLT (UL.obj K).N κ := by
    have hEq : #((UL.obj K).N) = Cardinal.lift.{u + 1, u} #(K.N) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.mk_congr
        { toFun := fun x ↦ ULift.up (SSet.N.mk (n := x.dim) x.simplex.down (fun h ↦ x.nonDegenerate (by
            rcases h with ⟨m, f, hf, y, hy⟩; exact ⟨m, f, hf, ULift.up y, ULift.ext hy⟩)))
          invFun := fun x ↦ SSet.N.mk (n := x.down.dim) (ULift.up x.down.simplex)
            (fun h ↦ x.down.nonDegenerate (by
              rcases h with ⟨m, f, hf, y, hy⟩; exact ⟨m, f, hf, y.down, congrArg ULift.down hy⟩))
          left_inv := fun x ↦ (SSet.N.ext_iff _ _).2 (by
            cases x with | mk nx sx => rfl)
          right_inv := fun x ↦ ULift.ext ((SSet.N.ext_iff _ _).2 (by
            cases x with | up nx => cases nx with | mk n sx => rfl)) }
    change Cardinal.lift.{u, u + 1} #((UL.obj K).N) < Cardinal.lift.{u + 1, u} κ
    rw [Cardinal.lift_id'.{u, u + 1}, hEq, Cardinal.lift_succ]
    exact Order.lt_succ_of_le (Cardinal.lift_le.2 (le_max_right _ _))
  exact (hLiftCone_iff q).1
    (isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts hClosed hfPush hfCop hKSmall
      (IndAmbient.liftCone.{u, u + 1} q) ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q).2 hq))

/-! #### Main Capstone Equivalence Theorems (HTT Theorem 6.4.4.5) -/

/-- **HTT Theorem 6.4.4.5 (arbitrary integer truncation degree `k ≥ -2`).**
Let `X` be a quasicategory admitting pullbacks and `w`-small colimits, with universal `w`-small
colimits (`HasSmallUniversalColimits.{u, w} X`) and disjoint coproducts (`HasDisjointCoproducts X`).
For any integer `k ≥ -2`, the following five conditions are equivalent:
1. Pushout descent for `k`-truncated morphisms (`HasTruncatedPushoutDescent k X`).
2. Localness of the class of `k`-truncated morphisms (`IsLocalArrowClass.{u, w} (truncatedMorphismClass k X)`).
3. The functor classifying the right fibration `𝒪_X^{(k)} → X` preserves all `w`-small limits
   (`RightFibrationClassifierPreservesSmallLimits.{u, w} k X`).
4. Small-colimit descent for `k`-truncated morphisms (`HasSmallTruncatedDescent.{u, w} k X`).
5. Biconditional small-colimit descent (`HasSmallTruncatedDescentIff.{u, w} k X`). -/
theorem truncatedMorphismDescent_tfae {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    {k : ℤ} (hk : -2 ≤ k) :
    List.TFAE
      [ HasTruncatedPushoutDescent k X
      , IsLocalArrowClass.{u, w} (truncatedMorphismClass k X)
      , RightFibrationClassifierPreservesSmallLimits.{u, w} k X
      , HasSmallTruncatedDescent.{u, w} k X
      , HasSmallTruncatedDescentIff.{u, w} k X ] := by
  tfae_have 1 ↔ 2 := hasTruncatedPushoutDescent_iff_isLocalArrowClass hColim hUniv hDis hk
  tfae_have 1 → 4 := hasSmallTruncatedDescent_of_pushoutDescent hColim hUniv hDis hk
  tfae_have 4 → 1 := hasTruncatedPushoutDescent_of_smallTruncatedDescent hColim hUniv hk
  tfae_have 3 → 4 := hasSmallTruncatedDescent_of_rightFibrationClassifier hColim hUniv
  tfae_have 4 → 3 := rightFibrationClassifierPreservesSmallLimits_of_smallTruncatedDescent hColim hUniv
  tfae_have 4 ↔ 5 := hasSmallTruncatedDescent_iff_hasSmallTruncatedDescentIff hColim hUniv k
  tfae_finish

/-- **HTT Theorem 6.4.4.5 (printed `n : ℕ` specialization at `(n - 2)`-truncated morphisms).** -/
theorem truncatedMorphismDescent_nat_tfae {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hDis : HasDisjointCoproducts X)
    (n : ℕ) :
    List.TFAE
      [ HasTruncatedPushoutDescent ((n : ℤ) - 2) X
      , IsLocalArrowClass.{u, w} (truncatedMorphismClass ((n : ℤ) - 2) X)
      , RightFibrationClassifierPreservesSmallLimits.{u, w} ((n : ℤ) - 2) X
      , HasSmallTruncatedDescent.{u, w} ((n : ℤ) - 2) X
      , HasSmallTruncatedDescentIff.{u, w} ((n : ℤ) - 2) X ] :=
  truncatedMorphismDescent_tfae hColim hUniv hDis (by omega)

end

end HigherToposTheory.TruncatedMorphismDescent

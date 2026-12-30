module

public import HigherToposTheory.Chapter7.ConnectedPointedObjects
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.CechDecalage
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms

/-!
# Eilenberg-MacLane objects and their Čech nerves (HTT Lemma 7.2.2.11(2))

Let `g : t ⟶ x` be a pointed object of an ∞-topos with `t` final. The loop object of `x` is the
pullback `l = t ×_x t`:
```
l ⟶ t
|     | g
t ⟶ x
   g
```
In the proof of [HTT Lemma 7.2.2.11(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=745)
(printed p. 728, observation (b)), `x` is connected, so `g` is an effective epimorphism. Then
`x` is `n`-truncated (`n`-connective) if and only if `l` is `(n - 1)`-truncated
(`(n - 1)`-connective), for `n ≥ 1`. For the Čech nerve `X•` of `g`, the object `X₁` is the loop
object.

- `ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare`: a connected pointed
  object `g` is an Eilenberg-MacLane object of degree `m + 1` if and only if its loop object is
  `m`-truncated and `m`-connective. Every pullback square with sides `g`, `g` is allowed.
- `ConnectivityAmbient.exists_loopObject`: the loop square exists.
- `IsInfinityTopos.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare`: the same in an ∞-topos.
- `ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf`: for a Čech nerve `W`
  of `g`, the pointed object `g` is an Eilenberg-MacLane object of degree `m + 1` if and only if
  every term `W_k` is `m`-truncated and `m`-connective (observations (a) and (b) of the proof). The
  squares `cechSquare W n` exhibit `W_{n+1} ⟶ W_n` as a base change of `g`
  (`IsCechNerveOf.exists_isSquareWithSides_cechSquare`), and for `n = 0` give the loop square.

The pointed object `g` is connected exactly when `g` is an effective epimorphism
(`ConnectivityAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject`), so the hypothesis
`hg` is the one of HTT.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Every pointed object `g : t ⟶ x` has a loop square: a pullback square with sides `g` and `g`. -/
theorem ConnectivityAmbient.exists_loopObject {C : SSet.{u}} (hC : ConnectivityAmbient C)
    {t x : C _⦋0⦌} (g : Edge t x) :
    ∃ (l : C _⦋0⦌) (f f' : Edge l t) (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      IsPullbackSquare S ∧ IsSquareWithSides S f f' g g :=
  letI := hC.quasicategory
  exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration g g

/-- **HTT Lemma 7.2.2.11(2), observation (b).** Let `g : t ⟶ x` be a pointed object with `t` final
which is an effective epimorphism, that is, `x` is connected. Let `S` be a pullback square
```
l ⟶ t
|     | g
t ⟶ x
   g
```
Then `x` is `(m + 1)`-truncated if and only if the loop object `l` is `m`-truncated. -/
theorem ConnectivityAmbient.isTruncatedObject_succ_iff_of_isPullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x l : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hS : IsPullbackSquare S)
    {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    letI := hC.quasicategory
    IsTruncatedObject ((m + 1 : ℕ) : ℤ) x ↔ IsTruncatedObject (m : ℤ) l := by
  let := hC.quasicategory
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  rw [hC.isTruncatedObject_iff_pointed ht hg (by positivity), hm,
    isTruncatedObject_source_iff_isTruncatedMorphism (isTruncatedObject_of_isFinal _ ht) f]
  exact isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism
    hC.hasUniversalColimitsOfShape hC.exists_isInfinityColimit hS h.left.symm h.top.symm
    h.bottom.symm h.right.symm hg (m : ℤ)

/-- **HTT Lemma 7.2.2.11(2), observation (b), connectivity.** In the situation of
`ConnectivityAmbient.isTruncatedObject_succ_iff_of_isPullbackSquare`, `x` is `(m + 1)`-connective
if and only if the loop object `l` is `m`-connective. -/
theorem ConnectivityAmbient.isNConnectiveObject_succ_iff_of_isPullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x l : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hS : IsPullbackSquare S)
    {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x ↔
      IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ)) l := by
  let := hC.quasicategory
  rw [hC.isNConnectiveObject_succ_iff_pointed ht hg, isNConnectiveObject_iff ht f]
  exact (hC.isNConnective_iff_of_isPullbackSquare hS h hg).symm

/-- **HTT Lemma 7.2.2.11(2), observation (b), for Eilenberg-MacLane objects.** Let `g : t ⟶ x` be a
connected pointed object (`t` final, `g` an effective epimorphism) and let `l` be its loop object,
given by any pullback square with sides `g` and `g`. Then `g` is an Eilenberg-MacLane object of
degree `m + 1` if and only if `l` is `m`-truncated and `m`-connective. -/
theorem ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x l : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hS : IsPullbackSquare S)
    {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    letI := hC.quasicategory
    IsEilenbergMacLaneObject (m + 1) (arrowVertexOfEdge g) ↔
      IsTruncatedObject (m : ℤ) l ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ)) l := by
  let := hC.quasicategory
  rw [isEilenbergMacLaneObject_arrowVertexOfEdge_iff, and_iff_right ht,
    hC.isTruncatedObject_succ_iff_of_isPullbackSquare ht hg hS h m,
    hC.isNConnectiveObject_succ_iff_of_isPullbackSquare ht hg hS h m]

/-- **HTT Lemma 7.2.2.11(2), observation (b), in an ∞-topos.** -/
theorem IsInfinityTopos.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t x l : X _⦋0⦌} (ht : IsFinal X t)
    {g : Edge t x} (hg : IsEffectiveEpimorphism g) {S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hS : IsPullbackSquare S) {f f' : Edge l t} (h : IsSquareWithSides S f f' g g) (m : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    IsEilenbergMacLaneObject (m + 1) (arrowVertexOfEdge g) ↔
      IsTruncatedObject (m : ℤ) l ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ)) l :=
  hX.connectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare ht hg hS h m

/-! ### The squares of a Čech nerve

For an augmented simplicial object `W`, the square of `W.decalageTransformation` over the edge
`[n] → [-1]` of `N(Δ₊)ᵒᵖ` (`cechSquare W n`) has the vertices `W_{n+1}`, `W_n`, `W₀` and `W₋₁`:
```
W_{n+1} ⟶ W₀
   |        |
  W_n  ⟶  W₋₁
```
Its right side is the augmentation `W₀ ⟶ W₋₁`. For a Čech nerve it is a pullback square
(`AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve`). For `n = 0`
it is the loop square of the augmentation. -/

section CechSquares

variable {C : SSet.{u}}

/-- The vertex `(i, j)` of a square `s : Δ¹ ⊗ Δ¹ ⟶ C`. -/
@[expose] def squareVertex (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
  SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
    (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ s)

theorem squareVertex_δ_horizontal (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (j k : Fin 2) :
    C.δ k (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ s)) = squareVertex s (Fin.rev k) j := by
  rw [squareVertex, ← stdSimplex.yonedaEquiv_δ_comp]
  congr 1
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
    fin_cases k <;> simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  · simp

theorem squareVertex_δ_vertical (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i k : Fin 2) :
    C.δ k (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
      (𝟙 (Δ[1] : SSet.{u})) ≫ s)) = squareVertex s i (Fin.rev k) := by
  rw [squareVertex, ← stdSimplex.yonedaEquiv_δ_comp]
  congr 1
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp
    fin_cases k <;> simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]

/-- The side `(0, j) ⟶ (1, j)` of a square. -/
@[expose] def cechSquareHorizontal (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (j : Fin 2) :
    Edge (squareVertex s 0 j) (squareVertex s 1 j) :=
  Edge.mk (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ s))
    (squareVertex_δ_horizontal s j 1) (squareVertex_δ_horizontal s j 0)

/-- The side `(i, 0) ⟶ (i, 1)` of a square. -/
@[expose] def cechSquareVertical (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i : Fin 2) :
    Edge (squareVertex s i 0) (squareVertex s i 1) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
    (𝟙 (Δ[1] : SSet.{u})) ≫ s))
    (squareVertex_δ_vertical s i 1) (squareVertex_δ_vertical s i 0)

/-- Every square has its four sides. -/
theorem isSquareWithSides_square (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsSquareWithSides s (cechSquareHorizontal s 0) (cechSquareVertical s 0) (cechSquareVertical s 1)
      (cechSquareHorizontal s 1) :=
  ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
    Equiv.symm_apply_apply _ _⟩

/-- The square of `W.decalageTransformation` over the edge `[n] → [-1]` of `N(Δ₊)ᵒᵖ`. -/
@[expose] def cechSquare (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  uncurry (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫
    W.decalageTransformation)

theorem cechSquare_vertex_zero_zero (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    squareVertex (cechSquare W n) 0 0 = W.app (op ⦋0⦌) (augmentedSimplexVertex (n + 1)) := by
  rw [squareVertex, cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1
  exact ComposableArrows.ext₀ rfl

theorem cechSquare_vertex_one_zero (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    squareVertex (cechSquare W n) 1 0 = W.app (op ⦋0⦌) (augmentedSimplexVertex n) := by
  rw [squareVertex, cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1

theorem cechSquare_vertex_zero_one (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    squareVertex (cechSquare W n) 0 1 = W.app (op ⦋0⦌) (augmentedSimplexVertex 0) := by
  rw [squareVertex, cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1

theorem cechSquare_vertex_one_one (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    squareVertex (cechSquare W n) 1 1 = W.app (op ⦋0⦌) augmentedEmptyVertex := by
  rw [squareVertex, cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1

/-- The right side of `cechSquare W n` is the augmentation `W₀ ⟶ W₋₁`. -/
theorem cechSquare_horizontal_one (W : AugmentedSimplicialObjectIn C) (n : ℕ) :
    (cechSquareHorizontal (cechSquare W n) 1).edge = W.app (op ⦋1⦌) augmentationEdge := by
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ cechSquare W n) = _
  rw [cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (subsingleton_augIdx_hom _ _ (augmentationEdge_obj_degree.{u} 0)
    (augmentationEdge_obj_degree.{u} 1)).elim _ _

/-- The bottom side of `cechSquare W 0` is the augmentation `W₀ ⟶ W₋₁`. -/
theorem cechSquare_zero_vertical_one (W : AugmentedSimplicialObjectIn C) :
    (cechSquareVertical (cechSquare W 0) 1).edge = W.app (op ⦋1⦌) augmentationEdge := by
  change SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (𝟙 (Δ[1] : SSet.{u})) ≫ cechSquare W 0) = _
  rw [cechSquare, AugmentedSimplicialObjectIn.decalageTransformation,
    uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  congr 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (subsingleton_augIdx_hom _ _ (augmentationEdge_obj_degree.{u} 0)
    (augmentationEdge_obj_degree.{u} 1)).elim _ _

/-- For a Čech nerve, `cechSquare W n` is a pullback square. -/
theorem isPullbackSquare_cechSquare [C.Quasicategory] {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerve W) (n : ℕ) : IsPullbackSquare (cechSquare W n) :=
  (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1
    (AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve hW n)

/-- The value of a Čech nerve of `f : c ⟶ d` at `[0]` is `c`. -/
private theorem IsCechNerveOf.app_augmentedSimplexVertex_zero {W : AugmentedSimplicialObjectIn C}
    {c d : C _⦋0⦌} {f : Edge c d} (hW : IsCechNerveOf W f) :
    W.app (op ⦋0⦌) (augmentedSimplexVertex 0) = c := by
  rw [← augmentationEdge_δ_one, ← f.src_eq, ← hW.2]
  exact ConcreteCategory.congr_hom (W.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    augmentationEdge

/-- For a Čech nerve `W` of `g : t ⟶ x`, the square over `[n] → [-1]` exhibits
`W_{n+1} ⟶ W_n` as a base change of `g`. -/
theorem IsCechNerveOf.exists_isSquareWithSides_cechSquare {W : AugmentedSimplicialObjectIn C}
    {t x : C _⦋0⦌} {g : Edge t x} (hW : IsCechNerveOf W g) (n : ℕ) :
    ∃ (L : Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex (n + 1)))
        (W.app (op ⦋0⦌) (augmentedSimplexVertex n)))
      (T : Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex (n + 1))) t)
      (B : Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex n)) x),
      IsSquareWithSides (cechSquare W n) L T B g := by
  have h0 := hW.app_augmentedSimplexVertex_zero
  obtain ⟨hl, ht, hb, hr⟩ := isSquareWithSides_square (cechSquare W n)
  refine ⟨(cechSquareHorizontal _ 0).ofEq (cechSquare_vertex_zero_zero W n)
      (cechSquare_vertex_one_zero W n),
    (cechSquareVertical _ 0).ofEq (cechSquare_vertex_zero_zero W n)
      ((cechSquare_vertex_zero_one W n).trans h0),
    (cechSquareVertical _ 1).ofEq (cechSquare_vertex_one_zero W n)
      ((cechSquare_vertex_one_one W n).trans hW.augmentation), hl, ht, hb, ?_⟩
  rw [← hr, cechSquare_horizontal_one, hW.2]

/-- For a Čech nerve `W` of `g : t ⟶ x`, the square over `[0] → [-1]` is a loop square of `g`
with vertex `W₁`. -/
theorem IsCechNerveOf.exists_isSquareWithSides_cechSquare_zero
    {W : AugmentedSimplicialObjectIn C} {t x : C _⦋0⦌} {g : Edge t x} (hW : IsCechNerveOf W g) :
    ∃ f f' : Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex 1)) t,
      IsSquareWithSides (cechSquare W 0) f f' g g := by
  have h0 := hW.app_augmentedSimplexVertex_zero
  obtain ⟨hl, ht, hb, hr⟩ := isSquareWithSides_square (cechSquare W 0)
  refine ⟨(cechSquareHorizontal _ 0).ofEq (cechSquare_vertex_zero_zero W 0)
      ((cechSquare_vertex_one_zero W 0).trans h0),
    (cechSquareVertical _ 0).ofEq (cechSquare_vertex_zero_zero W 0)
      ((cechSquare_vertex_zero_one W 0).trans h0), hl, ht, ?_, ?_⟩
  · rw [← hb, cechSquare_zero_vertical_one, hW.2]
  · rw [← hr, cechSquare_horizontal_one, hW.2]

end CechSquares

/-- **HTT Lemma 7.2.2.11(2), for the terms of the Čech nerve.** Let `g : t ⟶ x` be a connected
pointed object (`t` final, `g` an effective epimorphism) and let `W` be a Čech nerve of `g`. Then
`g` is an Eilenberg-MacLane object of degree `m + 1` if and only if every term `W_k`, `k ≥ 0`, is
`m`-truncated and `m`-connective. This is the statement in the proof of HTT: the pointed object
`W₀ ⟶ W₋₁` belongs to `EM_n(X)` if and only if each `W_k` is `(n - 1)`-truncated and
`(n - 1)`-connective. -/
theorem ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t) {g : Edge t x}
    (hg : IsEffectiveEpimorphism g) {W : AugmentedSimplicialObjectIn C} (hW : IsCechNerveOf W g)
    (m : ℕ) :
    letI := hC.quasicategory
    IsEilenbergMacLaneObject (m + 1) (arrowVertexOfEdge g) ↔
      ∀ k : ℕ, IsTruncatedObject (m : ℤ) (W.app (op ⦋0⦌) (augmentedSimplexVertex k)) ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ))
          (W.app (op ⦋0⦌) (augmentedSimplexVertex k)) := by
  let := hC.quasicategory
  constructor
  · intro hEM
    obtain ⟨-, hxT, hxC⟩ := (isEilenbergMacLaneObject_arrowVertexOfEdge_iff g).1 hEM
    have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have hgT : IsTruncatedMorphism (m : ℤ) g := by
      have h := (hC.isTruncatedObject_iff_pointed ht hg (by positivity)).1 hxT
      rwa [hm] at h
    have hgC := (hC.isNConnectiveObject_succ_iff_pointed ht hg m).1 hxC
    intro k
    induction k with
    | zero =>
      rw [IsCechNerveOf.app_augmentedSimplexVertex_zero hW]
      exact ⟨isTruncatedObject_of_isFinal _ ht, isNConnectiveObject_of_isFinal ht _⟩
    | succ k ih =>
      obtain ⟨L, T, B, h⟩ := hW.exists_isSquareWithSides_cechSquare k
      have hS := isPullbackSquare_cechSquare hW.1 k
      have hLT : IsTruncatedMorphism (m : ℤ) L :=
        isTruncatedMorphism_of_pullbackSquare hS h.left.symm h.right.symm hgT
      have hLC := hC.isNConnective_of_isPullbackSquare hS h hgC
      obtain ⟨p⟩ := exists_edge_to_isFinal ht (W.app (op ⦋0⦌) (augmentedSimplexVertex k))
      have hcomp : homMk L ≫ homMk p = homMk T := by
        obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
        exact hTerm.hom_ext _ _
      refine ⟨(isTruncatedObject_source_iff_isTruncatedMorphism ih.1 L).2 hLT,
        (isNConnectiveObject_iff ht T).2 (hC.isNConnective_comp hcomp hLC
          ((isNConnectiveObject_iff ht p).1 ih.2))⟩
  · intro H
    obtain ⟨f, f', h⟩ := hW.exists_isSquareWithSides_cechSquare_zero
    exact (hC.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare ht hg
      (isPullbackSquare_cechSquare hW.1 0) h m).2 (H 1)

/-- **HTT Lemma 7.2.2.11(2), for the terms of the Čech nerve, in an ∞-topos.** -/
theorem IsInfinityTopos.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t x : X _⦋0⦌} (ht : IsFinal X t)
    {g : Edge t x} (hg : IsEffectiveEpimorphism g) {W : AugmentedSimplicialObjectIn X}
    (hW : IsCechNerveOf W g) (m : ℕ) :
    letI := hX.connectivityAmbient.quasicategory
    IsEilenbergMacLaneObject (m + 1) (arrowVertexOfEdge g) ↔
      ∀ k : ℕ, IsTruncatedObject (m : ℤ) (W.app (op ⦋0⦌) (augmentedSimplexVertex k)) ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ))
          (W.app (op ⦋0⦌) (augmentedSimplexVertex k)) :=
  hX.connectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf ht hg hW m

end

end HigherToposTheory

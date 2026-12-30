module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# Squares with two parallel equivalences

Let `C` be an ∞-category. A square `σ : Δ¹ ⊗ Δ¹ ⟶ C` has two pairs of parallel edges. The edges
`SSet.ι₀ ≫ σ` and `SSet.ι₁ ≫ σ` run along the first factor of `Δ¹ ⊗ Δ¹`, from `(0, j)` to
`(1, j)`. The edges `leftCylinderEndpoint i Δ[1] ≫ σ` run along the second factor, from `(i, 0)`
to `(i, 1)`. This module shows that `σ` is a pullback square (`IsPullbackSquare`, HTT §4.4.2)
and a pushout square (`IsPushoutSquare`) as soon as the two edges of one pair are equivalences
(`IsEquivalenceEdge`). HTT has no numbered item for this fact. The Book needs it for
Example 6.1.6.2.

More precisely, suppose that one edge of a pair is an equivalence. For pullbacks this is the
edge ending at the corner `(1, 1)`. Then `σ` is a pullback square exactly when the other edge
of the pair is an equivalence:

* `isPullbackSquare_iff_isEquivalenceEdge_ι₀` and
  `isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero`;
* `isPullbackSquare_of_isEquivalenceEdge_ι` and
  `isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint`, when both edges are equivalences.

For pushouts the given equivalence is the edge starting at `(0, 0)`:

* `isPushoutSquare_iff_isEquivalenceEdge_ι₁` and
  `isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one`;
* `isPushoutSquare_of_isEquivalenceEdge_ι` and
  `isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint`.

The edge-level form is `isCartesianEdge_arrowTarget_iff_isEquivalenceEdge`. Let `F` be an edge of
`Fun(Δ¹, C)` whose target component is an equivalence. Then `F` is Cartesian for evaluation at
the target exactly when its source component is an equivalence. No hypothesis that target
evaluation is a Cartesian fibration is needed.

## Route

Read the square as an edge `F` of `Fun(Δ¹, C)` whose components are the two edges of the pair
(`horizontalArrowDiagram`). By HTT Lemma 6.1.1.1 (`isCartesianEdge_horizontalArrowDiagram_iff`),
`σ` is a pullback square exactly when `F` is Cartesian for evaluation at the target. Because the
target component of `F` is an equivalence, HTT Proposition 2.4.1.5
(`isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map`) shows that `F` is Cartesian exactly when
`F` is an equivalence of `Fun(Δ¹, C)`. An edge of `Fun(Δ¹, C)` is an equivalence exactly when
both of its components are (`isEquivalenceEdge_iff_pointwise` of `Chapter5/FactorizationHelpers`,
wrapping `PointwiseIsomorphisms.isIso_homMk_iff`, Riehl–Verity, Corollary D.4.19). The other pair
of edges reduces to this one by exchanging the two factors (`isPullbackSquare_swap`).

Pushouts follow by passing to the opposite ∞-category. `isPushoutSquare_iff_isPullbackSquare_op`
shows that `σ` is a pushout square exactly when the reversed square
`squareOpIso.inv ≫ opFunctor.map σ` is a pullback square in `Cᵒᵖ`. Reversal exchanges the two
edges of each pair and reverses each edge (`edgeOp`), and an edge is an equivalence exactly when
its reverse is (`isEquivalenceEdge_op_iff`).

The private Book declarations `isLimitDiagram_iff_postcomp_iso` and `nerve_poset_hom_ext` of
`Chapter4/PushoutPasting` are reused through `import all`. The private helper
`isEquivalenceEdge_map_iff` moved here from `Chapter6/DisjointCoproductPullback`, which now uses
`isCartesianEdge_arrowTarget_iff_isEquivalenceEdge` instead of its own copy of the argument.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Edges of `Fun(Δ¹, C)` -/

/-- The image of an edge `e` under `p` is an equivalence exactly when the edge `e ≫ p` is. -/
private theorem isEquivalenceEdge_map_iff {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge (e ≫ p) ↔
      IsIso (SSet.HomotopyCategory.homMk ((SSet.Edge.mk' (SSet.yonedaEquiv e)).map p)) := by
  let a := (SSet.Edge.mk' (SSet.yonedaEquiv e)).map p
  let b := SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ p))
  have h : a.edge = b.edge := by
    dsimp only [a, b]
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]
  exact ⟨isIso_homMk_of_edge_eq b a h.symm, isIso_homMk_of_edge_eq a b h⟩

/-- **Cartesian edges of `Fun(Δ¹, C)` over an equivalence.** Let `C` be an ∞-category and `F`
an edge of `Fun(Δ¹, C)`, that is, a map between two arrows of `C`, whose target component
`F ≫ arrowEndpoint C 1` is an equivalence. Then `F` is Cartesian for evaluation at the target
exactly when its source component `F ≫ arrowEndpoint C 0` is an equivalence.

By HTT Proposition 2.4.1.5, `F` is Cartesian exactly when `F` is an equivalence, because its
image is one. An edge of `Fun(Δ¹, C)` is an equivalence exactly when both components are. Target
evaluation is an inner fibration for every ∞-category `C` (`arrowTarget_innerFibration`). It
need not be a Cartesian fibration. -/
theorem isCartesianEdge_arrowTarget_iff_isEquivalenceEdge {C : SSet.{u}}
    [C.Quasicategory] (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : IsEquivalenceEdge (F ≫ arrowEndpoint C 1)) :
    IsCartesianEdge (arrowEndpoint C 1) F ↔ IsEquivalenceEdge (F ≫ arrowEndpoint C 0) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have he : IsEquivalenceEdge F ↔ IsCartesianEdge (arrowEndpoint C 1) F := by
    rw [IsEquivalenceEdge,
      isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1),
      Edge.mk'_edge, Equiv.symm_apply_apply]
    exact and_iff_left ((isEquivalenceEdge_map_iff (arrowEndpoint C 1) F).1 h₁)
  have hcomp (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry F =
        F ≫ arrowEndpoint C i := by
    change leftCylinderEndpoint i Δ[1] ≫ uncurry F = _
    rw [← curry_arrowEndpoint, curry_uncurry]
  rw [← he, isEquivalenceEdge_iff_pointwise]
  refine ⟨fun h ↦ hcomp 0 ▸ h (stdSimplex.obj₀Equiv.symm 0), fun h v ↦ ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  rw [hcomp i]
  match i with
  | 0 => exact h
  | 1 => exact h₁

/-! ### Pullback squares -/

/-- **A pullback square from equivalences along the first factor.** Let `σ : Δ¹ ⊗ Δ¹ ⟶ C` be a
square in an ∞-category whose edge from `(0, 1)` to `(1, 1)` is an equivalence. Then `σ` is a
pullback square exactly when its edge from `(0, 0)` to `(1, 0)` is an equivalence. -/
theorem isPullbackSquare_iff_isEquivalenceEdge_ι₀ {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ σ)) :
    IsPullbackSquare σ ↔ IsEquivalenceEdge (SSet.ι₀ ≫ σ) := by
  rw [← isCartesianEdge_horizontalArrowDiagram_iff,
    isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _
      ((horizontalArrowDiagram_endpoint_one σ).symm ▸ h₁),
    horizontalArrowDiagram_endpoint_zero]

/-- **A pullback square from equivalences along the first factor.** A square `σ : Δ¹ ⊗ Δ¹ ⟶ C`
in an ∞-category whose two edges `(0, j) ⟶ (1, j)` are equivalences is a pullback square. -/
theorem isPullbackSquare_of_isEquivalenceEdge_ι {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ σ))
    (h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ σ)) :
    IsPullbackSquare σ :=
  (isPullbackSquare_iff_isEquivalenceEdge_ι₀ σ h₁).2 h₀

/-- **A pullback square from equivalences along the second factor.** Let `σ : Δ¹ ⊗ Δ¹ ⟶ C` be a
square in an ∞-category whose edge from `(1, 0)` to `(1, 1)` is an equivalence. Then `σ` is a
pullback square exactly when its edge from `(0, 0)` to `(0, 1)` is an equivalence. -/
theorem isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero {C : SSet.{u}}
    [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₁ : IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ σ)) :
    IsPullbackSquare σ ↔ IsEquivalenceEdge (leftCylinderEndpoint 0 Δ[1] ≫ σ) := by
  rw [← isPullbackSquare_swap, isPullbackSquare_iff_isEquivalenceEdge_ι₀, ← Category.assoc,
    ι₀_braiding_eq_leftCylinderEndpoint]
  rwa [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]

/-- **A pullback square from equivalences along the second factor.** A square
`σ : Δ¹ ⊗ Δ¹ ⟶ C` in an ∞-category whose two edges `(i, 0) ⟶ (i, 1)` are equivalences is a
pullback square. -/
theorem isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint {C : SSet.{u}}
    [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsEquivalenceEdge (leftCylinderEndpoint 0 Δ[1] ≫ σ))
    (h₁ : IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ σ)) :
    IsPullbackSquare σ :=
  (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero σ h₁).2 h₀

/-! ### Pushout squares -/

/-- Postcomposing a square with an isomorphism `C ≅ D` preserves pushout squares. -/
private theorem isPushoutSquare_iff_comp_iso {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (e : C ≅ D) :
    IsPushoutSquare σ ↔ IsPushoutSquare (σ ≫ e.hom) := by
  rw [IsPushoutSquare, IsPushoutSquare, isColimitDiagram_iff_isLimitDiagram_op,
    isColimitDiagram_iff_isLimitDiagram_op,
    isLimitDiagram_iff_postcomp_iso _ (opFunctor.mapIso e)]
  simp only [Functor.mapIso_hom, Functor.map_comp, Category.assoc]

/-- The canonical isomorphism `Xᵒᵖᵒᵖ ≅ X`. -/
private abbrev doubleOpIso (X : SSet.{u}) : X.op.op ≅ X := opFunctorCompOpFunctorIso.app X

/-- Applying `opFunctor` twice to a map is conjugation by `doubleOpIso`. -/
private theorem map_map_eq {X Y : SSet.{u}} (f : X ⟶ Y) :
    opFunctor.map (opFunctor.map f) = (doubleOpIso X).hom ≫ f ≫ (doubleOpIso Y).inv := by
  ext n x
  rfl

/-- Reversing both factors of `Δ¹ ⊗ Δ¹` twice is the identity. -/
private theorem squareOpIso_inv_comp_map_squareOpIso_inv :
    squareOpIso.{u}.inv ≫ opFunctor.map squareOpIso.inv ≫ (doubleOpIso _).hom = 𝟙 _ := by
  apply (cancel_mono squareIsoNerve.hom).1
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨a, b⟩ := x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- **Pushout squares are pullback squares in the opposite.** A square `σ : Δ¹ ⊗ Δ¹ ⟶ C` is a
pushout square in `C` exactly when the reversed square `squareOpIso.inv ≫ opFunctor.map σ` is a
pullback square in `Cᵒᵖ`. This complements `isPullbackSquare_iff_isPushoutSquare_op`. -/
theorem isPushoutSquare_iff_isPullbackSquare_op {C : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ IsPullbackSquare (squareOpIso.inv ≫ opFunctor.map σ) := by
  have h : squareOpIso.inv ≫ opFunctor.map (squareOpIso.inv ≫ opFunctor.map σ) =
      σ ≫ (doubleOpIso C).inv := by
    rw [Functor.map_comp, map_map_eq, ← Category.assoc (opFunctor.map squareOpIso.inv),
      ← Category.assoc, squareOpIso_inv_comp_map_squareOpIso_inv, Category.id_comp]
  rw [isPullbackSquare_iff_isPushoutSquare_op, h]
  exact isPushoutSquare_iff_comp_iso σ (doubleOpIso C).symm

/-- Reversal sends the edge `(0, 0) ⟶ (1, 0)` to the reverse of the edge `(0, 1) ⟶ (1, 1)`. -/
private theorem ι₀_squareOpIso_inv :
    SSet.ι₀ ≫ squareOpIso.{u}.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) :=
  yonedaEquiv.injective rfl

/-- Reversal sends the edge `(0, 1) ⟶ (1, 1)` to the reverse of the edge `(0, 0) ⟶ (1, 0)`. -/
private theorem ι₁_squareOpIso_inv :
    SSet.ι₁ ≫ squareOpIso.{u}.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) :=
  yonedaEquiv.injective rfl

/-- Reversal sends the edge `(i, 0) ⟶ (i, 1)` to the reverse of the edge
`(1 - i, 0) ⟶ (1 - i, 1)`. -/
private theorem leftCylinderEndpoint_squareOpIso_inv (i : Fin 2) :
    leftCylinderEndpoint i Δ[1] ≫ squareOpIso.{u}.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (leftCylinderEndpoint i.rev Δ[1]) := by
  apply yonedaEquiv.injective
  fin_cases i <;> rfl

/-- Let `e ≫ squareOpIso.inv` be the reverse of an edge `e'` of `Δ¹ ⊗ Δ¹`. Then the edge `e` of
the reversed square is an equivalence in `Cᵒᵖ` exactly when the edge `e'` of `σ` is an
equivalence in `C`. -/
private theorem isEquivalenceEdge_reversed_iff {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) {e e' : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (he : e ≫ squareOpIso.inv = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e') :
    IsEquivalenceEdge (e ≫ squareOpIso.inv ≫ opFunctor.map σ) ↔ IsEquivalenceEdge (e' ≫ σ) := by
  rw [← Category.assoc, he, Category.assoc, ← Functor.map_comp]
  exact isEquivalenceEdge_op_iff

/-- **A pushout square from equivalences along the first factor.** Let `σ : Δ¹ ⊗ Δ¹ ⟶ C` be a
square in an ∞-category whose edge from `(0, 0)` to `(1, 0)` is an equivalence. Then `σ` is a
pushout square exactly when its edge from `(0, 1)` to `(1, 1)` is an equivalence. -/
theorem isPushoutSquare_iff_isEquivalenceEdge_ι₁ {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ σ)) :
    IsPushoutSquare σ ↔ IsEquivalenceEdge (SSet.ι₁ ≫ σ) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isPushoutSquare_iff_isPullbackSquare_op, isPullbackSquare_iff_isEquivalenceEdge_ι₀
    _ ((isEquivalenceEdge_reversed_iff σ ι₁_squareOpIso_inv).2 h₀)]
  exact isEquivalenceEdge_reversed_iff σ ι₀_squareOpIso_inv

/-- **A pushout square from equivalences along the first factor.** A square `σ : Δ¹ ⊗ Δ¹ ⟶ C`
in an ∞-category whose two edges `(0, j) ⟶ (1, j)` are equivalences is a pushout square. -/
theorem isPushoutSquare_of_isEquivalenceEdge_ι {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : IsEquivalenceEdge (SSet.ι₀ ≫ σ))
    (h₁ : IsEquivalenceEdge (SSet.ι₁ ≫ σ)) :
    IsPushoutSquare σ :=
  (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ h₀).2 h₁

/-- **A pushout square from equivalences along the second factor.** Let `σ : Δ¹ ⊗ Δ¹ ⟶ C` be a
square in an ∞-category whose edge from `(0, 0)` to `(0, 1)` is an equivalence. Then `σ` is a
pushout square exactly when its edge from `(1, 0)` to `(1, 1)` is an equivalence. -/
theorem isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one {C : SSet.{u}}
    [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsEquivalenceEdge (leftCylinderEndpoint 0 Δ[1] ≫ σ)) :
    IsPushoutSquare σ ↔ IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ σ) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isPushoutSquare_iff_isPullbackSquare_op,
    isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero
      _ ((isEquivalenceEdge_reversed_iff σ (leftCylinderEndpoint_squareOpIso_inv 1)).2 h₀)]
  exact isEquivalenceEdge_reversed_iff σ (leftCylinderEndpoint_squareOpIso_inv 0)

/-- **A pushout square from equivalences along the second factor.** A square
`σ : Δ¹ ⊗ Δ¹ ⟶ C` in an ∞-category whose two edges `(i, 0) ⟶ (i, 1)` are equivalences is a
pushout square. -/
theorem isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint {C : SSet.{u}}
    [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsEquivalenceEdge (leftCylinderEndpoint 0 Δ[1] ≫ σ))
    (h₁ : IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ σ)) :
    IsPushoutSquare σ :=
  (isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one σ h₀).2 h₁

end

end HigherToposTheory

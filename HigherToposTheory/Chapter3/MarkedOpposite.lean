module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Opposites of marked simplicial sets

HTT Remark 3.1.1.2 (April 9, 2017, printed p. 147,
[PDF p. 165](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=165)).

## The opposite

The opposite `Xᵒᵖ` of a marked simplicial set `X` has the opposite simplicial set
`SSet.opFunctor.obj X.obj` as underlying object. Its `1`-simplices are those of `X`, read in the
reverse direction, and we mark exactly the ones that are marked in `X` (`op`,
`mem_op_marked_iff`). A degenerate edge stays degenerate, so this is again a marked simplicial set.
The construction is a functor `oppositeFunctor`, and applying it twice gives back `X`
(`oppositeFunctorCompIso`), so it is an autoequivalence `oppositeEquivalence` of `Set⁺_Δ`. In this
sense the notion of a marked simplicial set is symmetric under reversal of simplices. The names
avoid `opFunctor` and `opEquivalence`, which `SSet` already uses. As for `SSet.op`, `op` is
protected, so that it does not hide `Opposite.op` where this namespace is open.

## Remark 3.1.1.2

The class of marked anodyne maps does not have this symmetry. The generator
`{1}♭ ⟶ (Δ¹)♯` of Definition 3.1.1.1 (2), with `n = 1`, is marked anodyne, but its opposite, which
includes the other vertex into the marked edge, is not
(`not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero`). The witness is the inclusion of
the vertex `0` into `Δ¹`, viewed as a map `(Δ⁰)♭ ⟶ (Δ¹)♯`. It satisfies the conditions of
Proposition 3.1.1.6, so it has the right lifting property against every marked anodyne map. Its
opposite does not lift against `{1}♭ ⟶ (Δ¹)♯`: the reversed edge of `Δ¹` leaves the image of the
vertex, and no edge of the point lies over it. Since the opposite is an equivalence, this is the
same as a failure of lifting for the opposite generator
(`not_hasLiftingProperty_oppositeFunctor_map_lastHornInclusion_zero`).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace MarkedSSet

/-! ### Edges of the opposite simplicial set -/

/-- An edge of `Xᵒᵖ`, viewed as the edge of `X` given by the same `1`-simplex. Its endpoints are
exchanged. -/
def unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) : (Δ[1] : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv (SSet.yonedaEquiv e))

theorem yonedaEquiv_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    SSet.yonedaEquiv (unopEdge e) = SSet.opObjEquiv (SSet.yonedaEquiv e) :=
  Equiv.apply_symm_apply _ _

theorem unopEdge_injective {X : SSet.{u}} :
    Function.Injective (unopEdge : ((Δ[1] : SSet.{u}) ⟶ X.op) → _) := by
  intro e e' h
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  rw [← yonedaEquiv_unopEdge, ← yonedaEquiv_unopEdge, h]

theorem unopEdge_comp {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) (f : X ⟶ Y) :
    unopEdge (e ≫ SSet.opFunctor.map f) = unopEdge e ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_unopEdge, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_unopEdge,
    SSet.opFunctor_map]
  rfl

theorem unopEdge_const {X : SSet.{u}} (x : X.op _⦋0⦌) :
    unopEdge (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X.op) = SSet.const (SSet.opObjEquiv x) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_unopEdge]
  rfl

theorem unopEdge_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op.op) :
    unopEdge (unopEdge e) = e ≫ SSet.opFunctorCompOpFunctorIso.hom.app X := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_unopEdge, yonedaEquiv_unopEdge, SSet.yonedaEquiv_comp]
  rfl

/-! ### The opposite of a marked simplicial set -/

/-- The opposite of a marked simplicial set: the opposite simplicial set, in which an edge is
marked when the same `1`-simplex is marked in `X`. -/
protected abbrev op (X : MarkedSSet.{u}) : MarkedSSet.{u} where
  obj := X.obj.op
  marked := {e | unopEdge e ∈ X.marked}
  const_mem x := by
    change unopEdge _ ∈ X.marked
    rw [unopEdge_const]
    exact X.const_mem _

theorem op_obj (X : MarkedSSet.{u}) : X.op.obj = X.obj.op :=
  rfl

theorem mem_op_marked_iff (X : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ X.obj.op) :
    e ∈ X.op.marked ↔ unopEdge e ∈ X.marked :=
  Iff.rfl

/-- The opposite of a map of marked simplicial sets. -/
def opMap {X Y : MarkedSSet.{u}} (f : X ⟶ Y) : X.op ⟶ Y.op where
  hom := SSet.opFunctor.map f.hom
  map_mem {e} he := by
    change unopEdge (e ≫ SSet.opFunctor.map f.hom) ∈ Y.marked
    rw [unopEdge_comp]
    exact f.map_mem he

/-- The opposite as an endofunctor of `Set⁺_Δ`, acting on maps by `SSet.opFunctor`. -/
def oppositeFunctor : MarkedSSet.{u} ⥤ MarkedSSet.{u} where
  obj X := X.op
  map f := opMap f
  map_id X := hom_ext (SSet.opFunctor.map_id X.obj)
  map_comp f g := hom_ext (SSet.opFunctor.map_comp f.hom g.hom)

@[simp]
theorem oppositeFunctor_obj (X : MarkedSSet.{u}) : oppositeFunctor.obj X = X.op :=
  rfl

@[simp]
theorem oppositeFunctor_map_hom {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    (oppositeFunctor.map f).hom = SSet.opFunctor.map f.hom :=
  rfl

/-- The identification `(Xᵒᵖ)ᵒᵖ ⟶ X` of the underlying simplicial sets is a map of marked
simplicial sets. -/
def opOpHom (X : MarkedSSet.{u}) : X.op.op ⟶ X where
  hom := SSet.opFunctorCompOpFunctorIso.hom.app X.obj
  map_mem {e} he := by
    change unopEdge (unopEdge e) ∈ X.marked at he
    rwa [unopEdge_unopEdge] at he

/-- The inverse identification `X ⟶ (Xᵒᵖ)ᵒᵖ`. -/
def opOpInv (X : MarkedSSet.{u}) : X ⟶ X.op.op where
  hom := SSet.opFunctorCompOpFunctorIso.inv.app X.obj
  map_mem {e} he := by
    change unopEdge (unopEdge (e ≫ SSet.opFunctorCompOpFunctorIso.inv.app X.obj)) ∈ X.marked
    rw [unopEdge_unopEdge, Category.assoc, Iso.inv_hom_id_app]
    exact he

/-- The opposite is an involution: `(Xᵒᵖ)ᵒᵖ ≅ X`, by the identification of the underlying
simplicial sets. -/
def opOpIso (X : MarkedSSet.{u}) : X.op.op ≅ X where
  hom := opOpHom X
  inv := opOpInv X
  hom_inv_id := hom_ext (Iso.hom_inv_id_app SSet.opFunctorCompOpFunctorIso X.obj)
  inv_hom_id := hom_ext (Iso.inv_hom_id_app SSet.opFunctorCompOpFunctorIso X.obj)

@[simp]
theorem opOpIso_hom_hom (X : MarkedSSet.{u}) :
    (opOpIso X).hom.hom = SSet.opFunctorCompOpFunctorIso.hom.app X.obj :=
  rfl

/-- The opposite functor is an involution. -/
def oppositeFunctorCompIso : oppositeFunctor.{u} ⋙ oppositeFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents opOpIso
    (fun f ↦ hom_ext (SSet.opFunctorCompOpFunctorIso.hom.naturality f.hom))

/-- The opposite is an autoequivalence of `Set⁺_Δ`. -/
def oppositeEquivalence : MarkedSSet.{u} ≌ MarkedSSet.{u} :=
  CategoryTheory.Equivalence.mk oppositeFunctor oppositeFunctor oppositeFunctorCompIso.symm
    oppositeFunctorCompIso

@[simp]
theorem oppositeEquivalence_functor : oppositeEquivalence.{u}.functor = oppositeFunctor :=
  rfl

@[simp]
theorem oppositeEquivalence_inverse : oppositeEquivalence.{u}.inverse = oppositeFunctor :=
  rfl

/-- A map lifts against the opposite of `p` exactly when its opposite lifts against `p`. -/
theorem hasLiftingProperty_oppositeFunctor_map_iff {A B X Y : MarkedSSet.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) :
    HasLiftingProperty (oppositeFunctor.map i) p ↔ HasLiftingProperty i (oppositeFunctor.map p) :=
  oppositeEquivalence.toAdjunction.hasLiftingProperty_iff i p

/-! ### Remark 3.1.1.2 -/

/-- The vertex `0` of `Δ¹` as a map `(Δ⁰)♭ ⟶ (Δ¹)♯`. -/
def vertexZeroToSharp : flat.obj (Δ[0] : SSet.{u}) ⟶ sharp.obj Δ[1] :=
  (sharpHomEquiv _ _).symm (SSet.stdSimplex.δ 1)

private theorem yonedaEquiv_comp_δ_one_apply {m : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Δ[0])
    (k : Fin (m + 1)) :
    (SSet.yonedaEquiv (g ≫ SSet.stdSimplex.δ (1 : Fin 2)) : Δ[1] _⦋m⦌) k = 0 := by
  rw [SSet.yonedaEquiv_comp]
  generalize SSet.yonedaEquiv g = s
  have hs : s k = 0 := Fin.ext (by have := (s k).isLt; omega)
  change Fin.succAbove 1 (s k) = 0
  rw [hs]
  rfl

/-- A map `Δⁿ⁺² ⟶ Δ¹` whose restriction to a horn passes through the vertex `0` is constant at
`0`: the horn contains every vertex. -/
private theorem eq_comp_δ_one_of_horn {n : ℕ} {i : Fin (n + 3)}
    {t : (Λ[n + 2, i] : SSet.{u}) ⟶ Δ[0]} {c : Δ[n + 2] ⟶ Δ[1]}
    (w : t ≫ SSet.stdSimplex.δ 1 = Λ[n + 2, i].ι ≫ c) :
    c = SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  refine SSet.stdSimplex.ext _ _ fun k ↦ ?_
  rw [yonedaEquiv_comp_δ_one_apply]
  obtain ⟨j, hj⟩ : ({i, k}ᶜ : Finset (Fin (n + 3))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_two (a := i) (b := k)
    omega
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hj.2)
  have hface : SSet.stdSimplex.δ j ≫ c =
      (SSet.horn.ι i j hj.1 ≫ t) ≫ SSet.stdSimplex.δ 1 := by
    rw [← SSet.horn.ι_ι i j hj.1, Category.assoc, Category.assoc, w]
  have h := congrArg (fun g ↦ (SSet.yonedaEquiv g : Δ[1] _⦋n + 1⦌) k') hface
  rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp_δ_one_apply,
    SSet.stdSimplex.δ_apply] at h

private instance innerFibration_stdSimplex_δ_one :
    SSet.InnerFibration (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  constructor
  rintro _ _ _ ⟨i, -, -⟩
  constructor
  intro t c sq
  exact ⟨⟨{ l := SSet.stdSimplex.isTerminalObj₀.from _
            fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            fac_right := (eq_comp_δ_one_of_horn sq.w).symm }⟩⟩

/-- The vertex inclusion `{0} ⊆ Δ¹` with the minimal and maximal markings satisfies the
conditions of Proposition 3.1.1.6. -/
theorem cartesianConditions_vertexZeroToSharp : CartesianConditions vertexZeroToSharp.{u} where
  innerFibration := innerFibration_stdSimplex_δ_one
  mem_marked_iff e := by
    let x : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
    have hx : SSet.const x = e := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨fun _ ↦ ⟨trivial, ?_⟩, fun _ ↦ ⟨x, hx⟩⟩
    rw [← hx]
    exact isPCartesianEdge_const (SSet.stdSimplex.δ (1 : Fin 2)) x
  exists_marked_lift y e _ h := by
    change SSet.stdSimplex.δ 0 ≫ e = y ≫ SSet.stdSimplex.δ 1 at h
    rcases stdSimplex_one_edge_cases e with h01 | rfl
    · refine ⟨SSet.stdSimplex.σ 0 ≫ y, (flat.obj _).comp_vertex_mem _ _,
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      change (SSet.stdSimplex.σ 0 ≫ y) ≫ SSet.stdSimplex.δ 1 = e
      rw [Category.assoc, ← h, ← stdSimplex_edge_eq_of_apply_eq e h01]
    · have hy : y = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hy, Category.id_comp, Category.comp_id] at h
      exact absurd h stdSimplex_δ_zero_ne_δ_one

/-- The inclusion `(Δ⁰)♭ ⟶ (Δ¹)♯` of the vertex `0` does not lift against the opposite of the
generator `{1}♭ ⟶ (Δ¹)♯`: no edge of the point lies over the reversed edge of `Δ¹`. -/
theorem not_hasLiftingProperty_oppositeFunctor_map_lastHornInclusion_zero :
    ¬ HasLiftingProperty (oppositeFunctor.map (lastHornInclusion 0)) vertexZeroToSharp.{u} := by
  intro hl
  rw [hasLiftingProperty_oppositeFunctor_map_iff] at hl
  change HasLiftingProperty _ (opMap vertexZeroToSharp) at hl
  rw [hasLiftingProperty_lastHornInclusion_zero_iff] at hl
  have hnat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ (0 : Fin 2))
  rw [SimplexCategory.rev_map_δ, show (0 : Fin 2).rev = 1 from rfl] at hnat
  obtain ⟨e', -, h₀, h₁⟩ := hl (SSet.stdSimplex.opIso ⦋0⦌).inv (SSet.stdSimplex.opIso ⦋1⦌).inv
    trivial hnat
  have he' : SSet.stdSimplex.δ 0 ≫ e' = SSet.stdSimplex.δ 1 ≫ e' := by
    rw [← cancel_mono (SSet.stdSimplex.opIso ⦋0⦌).hom]
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply stdSimplex_δ_zero_ne_δ_one.{u}
  rw [← cancel_mono (SSet.stdSimplex.opIso ⦋1⦌).inv, ← h₁, reassoc_of% he']

/-- HTT Remark 3.1.1.2. The generator `{1}♭ ⟶ (Δ¹)♯` of Definition 3.1.1.1 (2) is marked
anodyne, but its opposite is not: the inclusion `(Δ⁰)♭ ⟶ (Δ¹)♯` of the vertex `0` lifts against
every marked anodyne map, but not against this opposite. -/
theorem not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero :
    ¬ markedAnodyne.{u} (oppositeFunctor.map (lastHornInclusion 0)) := fun h ↦
  not_hasLiftingProperty_oppositeFunctor_map_lastHornInclusion_zero
    (cartesianConditions_vertexZeroToSharp.rlp_markedAnodyne _ h)

/-- HTT Remark 3.1.1.2. The opposite of a marked anodyne map need not be marked anodyne. -/
theorem exists_markedAnodyne_not_markedAnodyne_oppositeFunctor_map :
    ∃ (A B : MarkedSSet.{u}) (f : A ⟶ B),
      markedAnodyne f ∧ ¬ markedAnodyne (oppositeFunctor.map f) :=
  ⟨_, _, lastHornInclusion 0, markedAnodyne_lastHornInclusion 0,
    not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero⟩

end MarkedSSet

end HigherToposTheory

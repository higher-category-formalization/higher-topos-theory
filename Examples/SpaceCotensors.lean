module

import HigherToposTheory.Chapter5.SpaceCotensors
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Cotensors by spaces in posets, groups and spaces

* In the nerve of a poset an object `c` is its own cotensor by each nonempty simplicial set. An
  object is a cotensor of `c` by the empty simplicial set if and only if it is the greatest element.
* In the nerve of the group `ℤ/2` the object has no cotensor by the space with two points. The
  universal family would consist of two elements `l₀`, `l₁` of the group such that each pair of
  elements is `(l₀ e, l₁ e)` for some `e`.
* In the ∞-category of spaces each object has a cotensor by the circle.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory Opposite
  SSet
open LeanFormalizations.Quasicategories hiding simplicialJoinInl simplicialJoinInr simplicialJoin
  rightMappingSpace
open MonoidalClosed
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace SpaceCotensorsExample

section Poset

variable {P : Type} [PartialOrder P]

/-- The object of the nerve given by an element. -/
abbrev vertex (p : P) : (nerve P) _⦋0⦌ := ComposableArrows.mk₀ p

/-- A map to the nerve of a poset is determined by its values on vertices. -/
theorem nerve_hom_ext {T : SSet.{0}} {f g : T ⟶ nerve P}
    (h : ∀ t : T _⦋0⦌, f.app _ t = g.app _ t) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  refine ComposableArrows.ext (fun i ↦ ?_) fun i hi ↦ Subsingleton.elim _ _
  have hv := h (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
  exact congrArg (fun k : ComposableArrows P 0 ↦ k.obj 0) hv

instance subsingleton_hom (y a : (nerve P) _⦋0⦌) (T : SSet.{0}) :
    Subsingleton (T ⟶ cylinderMappingFiber y a) := by
  refine ⟨fun f g ↦ (cylinderMappingFiberHomEquiv y a).injective (Subtype.ext ?_)⟩
  apply nerve_hom_ext
  rintro ⟨i, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have h (j : Fin 2) (hj : leftCylinderEndpoint j T ≫ (cylinderMappingFiberHomEquiv y a f).val =
      leftCylinderEndpoint j T ≫ (cylinderMappingFiberHomEquiv y a g).val) :=
    congrArg (fun k ↦ k.app _ t) hj
  fin_cases i
  · exact h 0 (by rw [(cylinderMappingFiberHomEquiv y a f).property.1,
      (cylinderMappingFiberHomEquiv y a g).property.1])
  · exact h 1 (by rw [(cylinderMappingFiberHomEquiv y a f).property.2,
      (cylinderMappingFiberHomEquiv y a g).property.2])

theorem nonempty_iff (y a : P) :
    Nonempty ((cylinderMappingFiber (vertex y) (vertex a)) _⦋0⦌) ↔ y ≤ a := by
  rw [(cylinderMappingFiberVertexEquiv _ _).nonempty_congr]
  exact ⟨fun ⟨e⟩ ↦ leOfHom (nerve.homEquiv e), fun h ↦ ⟨nerve.homEquiv.symm (homOfLE h)⟩⟩

/-- In a poset, a map of mapping spaces is an equivalence as soon as its source is nonempty. -/
theorem isIso_of_nonempty {M : SSet.{0}} {y a : (nerve P) _⦋0⦌}
    (f : cylinderMappingFiber y a ⟶ M) (hM : ∀ T : SSet.{0}, Subsingleton (T ⟶ M))
    (h : Nonempty (M _⦋0⦌) → Nonempty ((cylinderMappingFiber y a) _⦋0⦌)) : IsIso f := by
  by_cases hs : Nonempty ((cylinderMappingFiber y a) _⦋0⦌)
  · obtain ⟨v⟩ := hs
    exact ⟨SSet.const v, Subsingleton.elim _ _, (hM M).elim _ _⟩
  · have he (n : SimplexCategoryᵒᵖ) : IsEmpty (M.obj n) := ⟨fun m ↦
      hs (h ⟨M.map (SimplexCategory.const ⦋0⦌ n.unop 0).op m⟩)⟩
    have : ∀ n, IsIso (f.app n) := fun n ↦ (isIso_iff_bijective _).2
      ⟨fun v ↦ ((he n).false (f.app n v)).elim, fun m ↦ ((he n).false m).elim⟩
    exact NatIso.isIso_of_isIso_app f

variable {K : SSet.{0}} (c : P)

instance subsingleton_hom_ihom (y a : (nerve P) _⦋0⦌) (T : SSet.{0}) :
    Subsingleton (T ⟶ (ihom K).obj (cylinderMappingFiber y a)) :=
  (uncurry_injective (A := K)).subsingleton

/-- The family of identities exhibits `c` as its cotensor by a nonempty simplicial set. -/
theorem isSpaceCotensor_of_nonempty (k : K _⦋0⦌) :
    IsSpaceCotensor (constantCylinder K (vertex c)) := fun y ↦ by
  have := isIso_of_nonempty (spaceCotensorComparison (constantCylinder K (vertex c)) y)
    inferInstance fun ⟨w⟩ ↦ ⟨((functionSpaceVertexEquiv K _).symm w).app _ k⟩
  infer_instance

/-- The cotensor by the empty simplicial set is the greatest element. -/
theorem isSpaceCotensor_empty_iff (a : P)
    (l : (⊥_ SSet.{0}) ⟶ cylinderMappingFiber (vertex a) (vertex c)) :
    IsSpaceCotensor l ↔ ∀ y : P, y ≤ a := by
  constructor
  · intro h y
    obtain ⟨e, -⟩ := h.exists_edge (y := vertex y) (initial.to _)
    exact leOfHom (nerve.homEquiv e)
  · intro h y
    obtain ⟨y, rfl⟩ := ComposableArrows.mk₀_surjective y
    have := isIso_of_nonempty (spaceCotensorComparison l (vertex y)) inferInstance
      fun _ ↦ (nonempty_iff y a).2 (h y)
    infer_instance

/-- So the natural numbers have no cotensor by the empty simplicial set. -/
example (c : ℕ) : IsEmpty (SpaceCotensor (nerve ℕ) (vertex c) (⊥_ SSet.{0})) := by
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨a, l, hl⟩ := t
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
  exact absurd ((isSpaceCotensor_empty_iff c a l).1 hl (a + 1)) (by omega)

end Poset

section Group

/-- The group `ℤ/2` as a category with one object. -/
abbrev G := SingleObj (Multiplicative (ZMod 2))

/-- The object of the nerve of `ℤ/2`. -/
abbrev pt : (nerve G) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star _)

/-- The edge given by an element of `ℤ/2`. -/
def edge (g : ZMod 2) : (nerve G).Edge pt pt :=
  nerve.edgeMk (Multiplicative.ofAdd g : Multiplicative (ZMod 2))

/-- The element of `ℤ/2` given by an edge. -/
def value (e : (nerve G).Edge pt pt) : ZMod 2 :=
  Multiplicative.toAdd (show Multiplicative (ZMod 2) from nerve.homEquiv e)

theorem value_edge (g : ZMod 2) : value (edge g) = g :=
  congrArg (fun k : Multiplicative (ZMod 2) ↦ Multiplicative.toAdd k)
    (nerve.homEquiv_edgeMk (C := G) _)

/-- The simplicial set with two points. -/
noncomputable abbrev TwoPoints : SSet.{0} := Δ[0] ⨿ Δ[0]

/-- The pair of edges given by two elements of `ℤ/2`. -/
noncomputable def pair (g h : ZMod 2) : TwoPoints ⟶ cylinderMappingFiber pt pt :=
  coprod.desc (edgeFamily Δ[0] (edge g)) (edgeFamily Δ[0] (edge h))

theorem app_of_comp (g h k : ZMod 2) (i : Δ[0] ⟶ TwoPoints)
    (hi : i ≫ pair g h = edgeFamily Δ[0] (edge k)) :
    cylinderMappingFiberVertexEquiv pt pt ((pair g h).app _ (yonedaEquiv i)) = edge k := by
  rw [← yonedaEquiv_comp, hi, edgeFamily, yonedaEquiv_const, Equiv.apply_symm_apply]

theorem add_eq_of_homMk {e f : (nerve G).Edge pt pt} {g : ZMod 2}
    (h : homMk e ≫ homMk f = homMk (edge g)) :
    value f + value e = g := by
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  exact (congrArg (fun k : Multiplicative (ZMod 2) ↦ Multiplicative.toAdd k)
    (nerve.homEquiv_comp s)).trans (value_edge g)

/-- **The object of the nerve of `ℤ/2` has no cotensor by two points.** -/
theorem isEmpty_spaceCotensor : IsEmpty (SpaceCotensor (nerve G) pt TwoPoints) := by
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨a, l, hl⟩ := t
  obtain ⟨⟨⟩, rfl⟩ := ComposableArrows.mk₀_surjective a
  -- The two elements of the universal pair.
  let v (i : Δ[0] ⟶ TwoPoints) : ZMod 2 :=
    value (cylinderMappingFiberVertexEquiv pt pt (l.app _ (yonedaEquiv i)))
  have key (g h : ZMod 2) : ∃ e : ZMod 2, v coprod.inl + e = g ∧ v coprod.inr + e = h := by
    obtain ⟨e, he⟩ := hl.exists_edge (pair g h)
    refine ⟨value e, ?_, ?_⟩
    · exact add_eq_of_homMk ((homMk_comp_of_map_eq he (yonedaEquiv coprod.inl)).trans
        (congrArg homMk (app_of_comp g h g _ (coprod.inl_desc _ _))))
    · exact add_eq_of_homMk ((homMk_comp_of_map_eq he (yonedaEquiv coprod.inr)).trans
        (congrArg homMk (app_of_comp g h h _ (coprod.inr_desc _ _))))
  obtain ⟨e, h₁, h₂⟩ := key 0 0
  obtain ⟨f, h₃, h₄⟩ := key 0 1
  revert h₁ h₂ h₃ h₄
  generalize v coprod.inl = i
  generalize v coprod.inr = j
  revert i j e f
  decide

end Group

/-- The free loop space of a space exists in the ∞-category of spaces. -/
example (X : KanCat.{0}) :
    Nonempty (SpaceCotensor spaces.{0} (spaces.ofKan X) (∂Δ[2] : SSet.{1})) :=
  have : FunctorToTypes.Small.{0} (∂Δ[2] : SSet.{1}) := fun _ ↦ inferInstance
  nonempty_spaceCotensor_spaces _ _

end SpaceCotensorsExample

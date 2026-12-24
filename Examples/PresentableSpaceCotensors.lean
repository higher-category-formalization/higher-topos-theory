module

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.PresentableSpaceCotensors
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj

/-!
# Powers in presentable ∞-categories

* A set `S` is a discrete simplicial set. In a presentable ∞-category the cotensor `x^S` is the
  power of `x`: a map `y ⟶ x^S` is a family of maps `y ⟶ x` indexed by `S`. For two points this is
  `x × x`, and `S` can be infinite.
* So the nerve of a nontrivial group is not presentable: its object `x` has no square `x × x`.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories hiding simplicialJoinInl simplicialJoinInr simplicialJoin
  rightMappingSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace PresentableSpaceCotensorsExample

/-- A set as a discrete simplicial set. -/
abbrev discrete (S : Type u) : SSet.{u} := (Functor.const _).obj S

/-- A family of maps `T ⟶ M` indexed by `S`, as a map from the product with `S`. -/
def glue {S : Type u} {T M : SSet.{u}} (k : S → (T ⟶ M)) : discrete S ⊗ T ⟶ M where
  app n := ↾fun p ↦ (k p.1).app n p.2
  naturality n m f := by
    ext ⟨s, t⟩
    exact NatTrans.naturality_apply (k s) f t

/-- A map from a discrete simplicial set is determined by its vertices. -/
theorem app_eq {S : Type u} {M : SSet.{u}} (m : discrete S ⟶ M) (n : SimplexCategoryᵒᵖ) (s : S) :
    m.app n s = M.map (n.unop.const ⦋0⦌ 0).op (m.app (op ⦋0⦌) s) :=
  NatTrans.naturality_apply m (n.unop.const ⦋0⦌ 0).op s

/-- A family of vertices, as a map from a discrete simplicial set. -/
def desc {S : Type u} {M : SSet.{u}} (v : S → M _⦋0⦌) : discrete S ⟶ M :=
  lift (𝟙 _) (𝟙 _) ≫ glue fun s ↦ SSet.const (v s)

theorem desc_app {S : Type u} {M : SSet.{u}} (v : S → M _⦋0⦌) (s : S) :
    (desc v).app (op ⦋0⦌) s = v s := by
  change M.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (v s) = v s
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, M.map_id]
  rfl

/-- The endpoints of an edge, as values of the corresponding map from `Δ[1]`. -/
theorem app_edge {M : SSet.{u}} {v w : M _⦋0⦌} (e : M.Edge v w) (i j : Fin 2)
    (hij : Fin.succAbove i 0 = j) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm j) =
      M.map (SimplexCategory.δ i).op e.edge := by
  rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm]
  congr 1
  exact stdSimplex.ext _ _ fun k ↦ hij.symm.trans
    (congrArg (Fin.succAbove i) (Subsingleton.elim (α := Fin 1) 0 k))

/-- Two maps from a discrete simplicial set to a Kan complex are equal in the homotopy category of
spaces if there is an edge between their values at each vertex. -/
theorem toKan_map_eq {S : Type u} {M : SSet.{u}} [M.KanComplex] {m m' : discrete S ⟶ M}
    (h : ∀ s : S, Nonempty (M.Edge (m.app (op ⦋0⦌) s) (m'.app (op ⦋0⦌) s))) :
    toKanHomotopyCategory.map m = toKanHomotopyCategory.map m' := by
  let E s := (h s).some
  have key (i j : Fin 2) (hij : Fin.succAbove i 0 = j) (k : discrete S ⟶ M)
      (hk : ∀ s, M.map (SimplexCategory.δ i).op (E s).edge = k.app (op ⦋0⦌) s) :
      lift (𝟙 (discrete S)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        glue (fun s ↦ yonedaEquiv.symm (E s).edge) = k := by
    ext n s
    refine Eq.trans ?_ (app_eq k n s).symm
    rw [← hk s, ← app_edge (E s) i j hij]
    exact NatTrans.naturality_apply (yonedaEquiv.symm (E s).edge)
      (n.unop.const ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm j)
  rw [toKanHomotopyCategory_map_eq_iff_homotopy]
  exact ⟨simplicialHomotopyOfCylinder (glue fun s ↦ yonedaEquiv.symm (E s).edge)
    (key 1 0 rfl m fun s ↦ (E s).src_eq) (key 0 1 rfl m' fun s ↦ (E s).tgt_eq)⟩

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- **Powers.** In a presentable ∞-category each object `x` has a power by each small set `S`:
an object `p` with edges `π s : p ⟶ x`, such that each family of edges `f s : y ⟶ x` is given by an
edge `y ⟶ p`, unique in the homotopy category. The object `p` is the cotensor `x^S`. -/
theorem exists_power (hC : IsPresentableQuasicategory.{u, u + 1} C) (x : C _⦋0⦌)
    (S : Type (u + 1)) [Small.{u} S] :
    ∃ (p : C _⦋0⦌) (π : S → C.Edge p x), ∀ (y : C _⦋0⦌) (f : S → C.Edge y x),
      ∃ e : C.Edge y p, (∀ s, homMk e ≫ homMk (π s) = homMk (f s)) ∧
        ∀ e' : C.Edge y p, (∀ s, homMk e' ≫ homMk (π s) = homMk (f s)) → homMk e' = homMk e := by
  have : FunctorToTypes.Small.{u} (discrete S) := fun _ ↦ inferInstanceAs (Small.{u} S)
  obtain ⟨t⟩ := hC.nonempty_spaceCotensor x (discrete S)
  refine ⟨t.obj, fun s ↦ cylinderMappingFiberVertexEquiv _ _ (t.family.app _ s), fun y f ↦ ?_⟩
  have := cylinderMappingFiber_kanComplex y x
  obtain ⟨e, he⟩ := t.isSpaceCotensor.exists_edge
    (desc fun s ↦ (cylinderMappingFiberVertexEquiv y x).symm (f s))
  have he₀ (s : S) := homMk_comp_of_map_eq he s
  simp only [desc_app, Equiv.apply_symm_apply] at he₀
  refine ⟨e, he₀, fun e' he' ↦ t.isSpaceCotensor.edge_unique (toKan_map_eq fun s ↦ ?_)⟩
  have h (e : C.Edge y t.obj) := homMk_comp_of_map_eq (l := t.family) (e := e) rfl s
  have h := (h e').symm.trans (((he' s).trans (he₀ s).symm).trans (h e))
  simpa only [Equiv.symm_apply_apply] using (homMk_eq_iff_nonempty_cylinderMappingFiberEdge _ _).1 h

/-- The product `x × x` is the cotensor by two points. -/
theorem exists_square (hC : IsPresentableQuasicategory.{u, u + 1} C) (x : C _⦋0⦌) :
    ∃ (p : C _⦋0⦌) (π₁ π₂ : C.Edge p x), ∀ (y : C _⦋0⦌) (f g : C.Edge y x),
      ∃ e : C.Edge y p, homMk e ≫ homMk π₁ = homMk f ∧ homMk e ≫ homMk π₂ = homMk g := by
  obtain ⟨p, π, h⟩ := exists_power hC x (ULift Bool)
  refine ⟨p, π ⟨true⟩, π ⟨false⟩, fun y f g ↦ ?_⟩
  obtain ⟨e, he, -⟩ := h y fun s ↦ bif s.down then f else g
  exact ⟨e, he ⟨true⟩, he ⟨false⟩⟩

/-- The group element of a composite of edges in the nerve of a group. -/
theorem mul_eq_of_homMk {G : Type (u + 1)} [Group G] {x y z : (nerve (SingleObj G)) _⦋0⦌}
    {e : (nerve (SingleObj G)).Edge x y} {f : (nerve (SingleObj G)).Edge y z}
    {g : (nerve (SingleObj G)).Edge x z} (h : homMk e ≫ homMk f = homMk g) :
    (nerve.homEquiv f : G) * (nerve.homEquiv e : G) = (nerve.homEquiv g : G) := by
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  exact nerve.homEquiv_comp s

/-- **The nerve of a nontrivial group is not presentable**, because the object has no square. -/
theorem not_isPresentable_nerve_group (G : Type (u + 1)) [Group G] [Nontrivial G] :
    ¬ IsPresentableQuasicategory.{u, u + 1} (nerve (SingleObj G)) := by
  intro hC
  let x : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨p, π₁, π₂, h⟩ := exists_square hC x
  let edge (g : G) : (nerve (SingleObj G)).Edge x x := nerve.homEquiv.symm g
  have hedge (g : G) : (nerve.homEquiv (edge g) : G) = g := nerve.homEquiv.apply_symm_apply _
  obtain ⟨e, h₁, h₂⟩ := h x (edge 1) (edge 1)
  obtain ⟨e', h₁', h₂'⟩ := h x (edge 1) (edge g)
  replace h₁ := mul_eq_of_homMk h₁
  replace h₂ := mul_eq_of_homMk h₂
  replace h₁' := mul_eq_of_homMk h₁'
  replace h₂' := mul_eq_of_homMk h₂'
  rw [hedge] at h₁ h₂ h₁' h₂'
  have he := mul_left_cancel (h₁.trans h₁'.symm)
  exact hg (h₂'.symm.trans ((congrArg _ he.symm).trans h₂))

end PresentableSpaceCotensorsExample

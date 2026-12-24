module

public import HigherToposTheory.Chapter1.SimplicialNerve
import HigherToposTheory.Chapter1.SimplicialGroupFibrations
public import LeanFormalizations.Quasicategories.KanReplacement
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Tactic.Abel
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Simplicial categories with one object from crossed modules of abelian groups

A crossed module of abelian groups consists of a homomorphism `∂ : A → G` of abelian groups and an
action of `G` on `A` such that `∂ (g • x) = ∂ x` and `∂ x` acts trivially on `A`. It gives a
groupoid with a strict multiplication: the objects are the elements of `G`, the arrows from `g` to
`h` are the `x : A` with `h = ∂ x + g`, and the product of `x : g ⟶ h` and `x' : g' ⟶ h'` is
`x + g • x' : g + g' ⟶ h + h'`.

We describe the nerve of this groupoid by cocycles. An `n`-simplex is a family of `gᵢ : G` and
`xᵢⱼ : A` for `0 ≤ i, j ≤ n` with `gⱼ = ∂ xᵢⱼ + gᵢ` and `xᵢⱼ + xⱼₖ = xᵢₖ`. The multiplication makes
the nerve a simplicial group (`simplicialGroup`), so it is a Kan complex. The simplicial category
`Delooping` has one object, with this simplicial group as its hom object.

A function `u` from the vertices of a simplex to `A` changes the simplex into another one
(`Simplex.gauge`). If two maps into the nerve differ by such a change, where `u` depends on the
vertices only, then they are homotopic (`homotopyOfGauge`). In terms of the groupoid, this is the
homotopy given by a natural transformation.

These simplicial categories are used for the last assertion of
[HTT Remark 1.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36), April 2017, printed
p. 18, in `HigherToposTheory.Chapter4.HomotopyCategoryCounterexample`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A crossed module `∂ : Fiber → Base` in which both groups are abelian, written additively. For
an abelian group `Fiber` the Peiffer identity says that boundaries act trivially. -/
structure AbelianCrossedModule where
  /-- The group of objects. -/
  Base : Type u
  /-- The group of arrows out of the object `0`. -/
  Fiber : Type u
  [baseGroup : AddCommGroup Base]
  [fiberGroup : AddCommGroup Fiber]
  /-- The boundary homomorphism. -/
  boundary : Fiber →+ Base
  /-- The action of the base on the fiber. -/
  act : Base → Fiber →+ Fiber
  act_zero (x : Fiber) : act 0 x = x
  act_add (g h : Base) (x : Fiber) : act (g + h) x = act g (act h x)
  boundary_act (g : Base) (x : Fiber) : boundary (act g x) = boundary x
  act_boundary (x y : Fiber) : act (boundary x) y = y

namespace AbelianCrossedModule

attribute [instance] baseGroup fiberGroup

variable (K : AbelianCrossedModule.{u})

/-- A simplex with vertices `ι` of the nerve of the groupoid of a crossed module. -/
@[ext]
structure Simplex (ι : Type) where
  /-- The vertices. -/
  base : ι → K.Base
  /-- The edges. -/
  fiber : ι → ι → K.Fiber
  base_eq (i j : ι) : base j = K.boundary (fiber i j) + base i
  cocycle (i j k : ι) : fiber i j + fiber j k = fiber i k

namespace Simplex

variable {K} {ι κ : Type}

/-- Reindexing of the vertices. -/
@[simps]
def pullback (s : K.Simplex ι) (f : κ → ι) : K.Simplex κ where
  base i := s.base (f i)
  fiber i j := s.fiber (f i) (f j)
  base_eq _ _ := s.base_eq _ _
  cocycle _ _ _ := s.cocycle _ _ _

@[simp]
theorem fiber_self (s : K.Simplex ι) (i : ι) : s.fiber i i = 0 :=
  add_eq_left.1 (s.cocycle i i i)

/-- All vertices of a simplex act on the fiber in the same way. -/
theorem act_base (s : K.Simplex ι) (i j : ι) (x : K.Fiber) :
    K.act (s.base j) x = K.act (s.base i) x := by
  rw [s.base_eq i j, K.act_add, K.act_boundary]

instance : Zero (K.Simplex ι) :=
  ⟨⟨0, 0, by simp, by simp⟩⟩

instance : Add (K.Simplex ι) :=
  ⟨fun s t ↦
    { base := fun i ↦ s.base i + t.base i
      fiber := fun i j ↦ s.fiber i j + K.act (s.base i) (t.fiber i j)
      base_eq := fun i j ↦ by
        rw [s.base_eq i j, t.base_eq i j, map_add, K.boundary_act]
        abel
      cocycle := fun i j k ↦ by
        rw [s.act_base i j, ← s.cocycle i j k, ← t.cocycle i j k, map_add]
        abel }⟩

instance : Neg (K.Simplex ι) :=
  ⟨fun s ↦
    { base := fun i ↦ -s.base i
      fiber := fun i j ↦ -K.act (-s.base i) (s.fiber i j)
      base_eq := fun i j ↦ by
        rw [s.base_eq i j, map_neg, K.boundary_act]
        abel
      cocycle := fun i j k ↦ by
        have h : K.act (-s.base j) (s.fiber j k) = K.act (-s.base i) (s.fiber j k) := by
          rw [s.base_eq i j, neg_add, ← map_neg, K.act_add, K.act_boundary]
        rw [h, ← s.cocycle i j k, map_add]
        abel }⟩

@[simp] theorem zero_base (i : ι) : (0 : K.Simplex ι).base i = 0 := rfl
@[simp] theorem zero_fiber (i j : ι) : (0 : K.Simplex ι).fiber i j = 0 := rfl
@[simp] theorem add_base (s t : K.Simplex ι) (i : ι) : (s + t).base i = s.base i + t.base i := rfl
@[simp] theorem add_fiber (s t : K.Simplex ι) (i j : ι) :
    (s + t).fiber i j = s.fiber i j + K.act (s.base i) (t.fiber i j) := rfl
@[simp] theorem neg_base (s : K.Simplex ι) (i : ι) : (-s).base i = -s.base i := rfl
@[simp] theorem neg_fiber (s : K.Simplex ι) (i j : ι) :
    (-s).fiber i j = -K.act (-s.base i) (s.fiber i j) := rfl

/-- The multiplication of the groupoid makes the simplices with vertices `ι` a group. It need
not be commutative when the action is nontrivial. -/
instance : AddGroup (K.Simplex ι) :=
  AddGroup.ofLeftAxioms
    (fun a b c ↦ by ext <;> simp [add_assoc, K.act_add])
    (fun a ↦ by ext <;> simp [K.act_zero])
    (fun a ↦ by ext <;> simp)

/-- Change each vertex `i` along the arrow `u i`. -/
@[simps]
def gauge (s : K.Simplex ι) (u : ι → K.Fiber) : K.Simplex ι where
  base i := K.boundary (u i) + s.base i
  fiber i j := s.fiber i j + (u j - u i)
  base_eq i j := by
    rw [s.base_eq i j, map_add, map_sub]
    abel
  cocycle i j k := by
    rw [← s.cocycle i j k]
    abel

@[simp]
theorem gauge_zero (s : K.Simplex ι) : s.gauge (fun _ ↦ 0) = s := by
  ext <;> simp

/-- Changing the vertices commutes with reindexing. -/
theorem pullback_gauge (s : K.Simplex ι) (u : ι → K.Fiber) (f : κ → ι) :
    (s.gauge u).pullback f = (s.pullback f).gauge (u ∘ f) :=
  rfl

end Simplex

/-- The nerve of the groupoid of a crossed module. -/
def simplicialGroup : SSet.{u} where
  obj n := K.Simplex (Fin (n.unop.len + 1))
  map f := ↾fun s ↦ s.pullback f.unop.toOrderHom

instance (n : SimplexCategoryᵒᵖ) : AddGroup (K.simplicialGroup.obj n) :=
  inferInstanceAs (AddGroup (K.Simplex (Fin (n.unop.len + 1))))

/-- The nerve of the groupoid of a crossed module is a simplicial group, hence a Kan complex. -/
instance kanComplex_simplicialGroup : K.simplicialGroup.KanComplex :=
  by
  refine kanComplex_of_map_add fun f a b ↦ ?_
  change Simplex.pullback (K := K) (ι := Fin _) (a + b) _ =
    Simplex.pullback (K := K) a _ + Simplex.pullback (K := K) b _
  rfl

/-- The type of objects of the simplicial category with one object given by a crossed module. -/
def Delooping (_ : AbelianCrossedModule.{u}) : Type u := PUnit.{u + 1}

instance : Unique K.Delooping := inferInstanceAs (Unique PUnit.{u + 1})

/-- The multiplication of the simplicial group. -/
def multiplication : K.simplicialGroup ⊗ K.simplicialGroup ⟶ K.simplicialGroup where
  app _ := ↾fun p ↦ p.1 + p.2
  naturality _ _ _ := rfl

/-- The simplicial category with one object whose hom object is the nerve of the groupoid of the
crossed module, with composition given by the multiplication. -/
instance : EnrichedCategory SSet.{u} K.Delooping where
  Hom _ _ := K.simplicialGroup
  id _ := { app := fun _ ↦ ↾fun _ ↦ 0, naturality := fun _ _ _ ↦ rfl }
  comp _ _ _ := K.multiplication
  id_comp _ _ := by
    ext n s
    exact zero_add (M := K.Simplex _) s
  comp_id _ _ := by
    ext n s
    exact add_zero (M := K.Simplex _) s
  assoc _ _ _ _ := by
    ext n s
    exact add_assoc (G := K.Simplex _) s.1 s.2.1 s.2.2

/-- `Delooping` as an object of the category of small simplicial categories. -/
abbrev simplicialCategory : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} K.Delooping

variable {K}

/-- The cylinder on `F` which moves each vertex `x` at the end `1` along `θ x`. -/
def gaugeCylinder {X : SSet.{u}} (F : X ⟶ K.simplicialGroup) (θ : X _⦋0⦌ → K.Fiber) :
    X ⊗ Δ[1] ⟶ K.simplicialGroup where
  app n := ↾fun p ↦ Simplex.gauge (K := K) (F.app n p.1) fun i ↦
    if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then 0
    else θ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op p.1)
  naturality m n f := by
    ext p
    refine congrArg₂ (Simplex.gauge (K := K)) (F.naturality_apply f p.1) (funext fun i ↦ ?_)
    exact congrArg (fun y ↦ if (stdSimplex.objEquiv p.2).toOrderHom (f.unop.toOrderHom i) = 0
      then 0 else θ y) (ConcreteCategory.congr_hom
        (X.map_comp f (SimplexCategory.const ⦋0⦌ n.unop i).op) p.1).symm

/-- Two maps to the nerve which differ by a gauge transformation, given by a function on the
vertices of the source, are homotopic. -/
noncomputable def homotopyOfGauge {X : SSet.{u}} (F G : X ⟶ K.simplicialGroup)
    (θ : X _⦋0⦌ → K.Fiber)
    (h : ∀ n (x : X.obj n), G.app n x = Simplex.gauge (K := K) (F.app n x)
      fun i ↦ θ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)) :
    SSet.Homotopy F G := by
  refine LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (gaugeCylinder F θ) ?_ ?_
  · ext n x
    exact Simplex.gauge_zero (K := K) (F.app n x)
  · ext n x
    exact (h n x).symm

end AbelianCrossedModule

end HigherToposTheory

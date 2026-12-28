module

public import HigherToposTheory.Chapter7.WielandWalkBase
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The two alternating directions inside the symmetric group

We compare chains modulo simultaneous left translation by testing
against every invariant linear map. The intended comparison swaps
the two double transpositions by conjugation.
-/

@[expose] public section
open CategoryTheory SSet
namespace HigherToposTheory.WielandTower.Exchange
noncomputable section

abbrev R := Walk.R
abbrev E (A : Type) := nerve (Codiscrete A)
abbrev S := Equiv.Perm (Fin 4)

/-- Horizontal translation of the four corners. -/
def a : S := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Vertical translation of the four corners. -/
def b : S := Equiv.swap 0 2 * Equiv.swap 1 3

/-- Reflection across the diagonal. -/
def t : S := Equiv.swap 1 2

/-- Act on each vertex of a homogeneous simplex. -/
def act (f : S → S) : E S ⟶ E S where
  app _ := TypeCat.ofHom fun x => Codiscrete.equivFun.symm (f ∘ Codiscrete.equivFun x)
  naturality _ _ _ := by ext x : 3; apply Codiscrete.equivFun.injective; rfl

abbrev L (g : S) := act (g * ·)
abbrev N (f : E S ⟶ E S) := normalizedChainComplexMap f R
abbrev C := (E S).normalizedChainComplex R
abbrev Chain (i : ℕ) := R ⟶ C.X i

/-- Interchange the two directions by conjugation. -/
def conjMap := act (fun g => t * g * t)

/-- Equality detected by all translation-invariant linear maps. -/
def orbitEq {i : ℕ} (x y : Chain i) : Prop :=
  ∀ (V : ModuleCat.{0} (ZMod 2)) (q : C.X i ⟶ V), (∀ g, (N (L g)).f i ≫ q = q) →
    x ≫ q = y ≫ q

/-- Realize both coordinates by double transpositions. -/
def embed (v : Walk.V) : S :=
  (if v.1 = 0 then 1 else a) * (if v.2 = 0 then 1 else b)

/-- The associated simplicial map on homogeneous tuples. -/
def inclusion : Walk.E ⟶ E S := nerveMap (Codiscrete.functorOfFun embed)

/-- The shuffle starting at the identity in the symmetric group. -/
def image (n p : ℕ) : Chain n :=
  Walk.shuffle n p 0 ≫ (normalizedChainComplexMap inclusion R).f n

end
end HigherToposTheory.WielandTower.Exchange

module

public import HigherToposTheory.Chapter7.WielandReaderOrbit
public import HigherToposTheory.Chapter7.WielandReaderIndex
public import HigherToposTheory.Chapter7.WielandPermutationCorners

/-!
# Four identical evaluations on nested cuts

A graded functional evaluates a homogeneous quadruple by multiplying its four values.
This product is symmetric, so the two inner orientations can be set to zero before
summing the weighted cells of the prescription.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet HomologicalComplex
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section

/-- A linear functional on each homogeneous component, with no differential condition. -/
abbrev Reader (X : Target) := ∀ i, X.X i ⟶ Exchange.R

variable {X : Target}

/-- Multiply the two evaluations on each summand of the total tensor product. -/
def twice (u : Reader X) : Reader (X ⊗ X) := fun n =>
  (((Swap.F.mapBifunctorHomologicalComplex Swap.c Swap.c).obj X).obj X).totalDesc
    (c₁₂ := Swap.c) (i₁₂ := n) (A := Exchange.R) fun i j _ =>
    ModuleCat.ofHom ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
      (TensorProduct.map (u i).hom (u j).hom))

/-- On a pure tensor in a given bidegree, the evaluation is the product of the two values. -/
theorem twice_join (u : Reader X) {i j n : ℕ} (h : i + j = n) (a : X.X i) (b : X.X j) :
    twice u n (joinCut (X := X) h a b) = (u i a : ZMod 2) * u j b := by
  have e : ιTensorObj X X i j n h ≫ twice u n =
      ModuleCat.ofHom ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
        (TensorProduct.map (u i).hom (u j).hom)) := by
    unfold twice
    exact HomologicalComplex₂.ι_totalDesc _ _ i j h
  exact ConcreteCategory.congr_hom e (a ⊗ₜ[ZMod 2] b)

/-- Evaluate a homogeneous element in its own degree. -/
def readElem (u : Reader X) (x : Elem X) : ZMod 2 := u x.1 x.2

/-- Pairing homogeneous elements multiplies their evaluations. -/
theorem twice_pair (u : Reader X) (x y : Elem X) :
    readElem (twice u) (pair x y) = readElem u x * readElem u y :=
  twice_join u rfl x.2 y.2

/-- The iterated pairing evaluates a quadruple by the product of its four values. -/
theorem read_quad (u : Reader X) (x : Fin 4 → Elem X) :
    readElem (twice (twice u)) (quad x) = ∏ i, readElem u (x i) := by
  rw [quad, twice_pair, twice_pair, twice_pair, Fin.prod_univ_four, ← mul_assoc]

/-- Permuting a homogeneous quadruple preserves its product of identical evaluations. -/
theorem read_perm (u : Reader X) (g : Exchange.S) (x : Fin 4 → Elem X) :
    readElem (twice (twice u)) (push (perm X g) (quad x)) =
      readElem (twice (twice u)) (quad x) := by
  rw [spec, read_quad, read_quad]
  exact Equiv.prod_comp g⁻¹ (fun i => readElem u (x i))

/-- Four identical evaluations are invariant in each total degree.
The argument adapts `Permutation.fourExt` to graded functionals. -/
theorem twice_invariant (u : Reader X) (g : Exchange.S) (n : ℕ) :
    (perm X g).f n ≫ twice (twice u) n = twice (twice u) n := by
  let left := fun n => (perm X g).f n ≫ twice (twice u) n
  let right := twice (twice u)
  apply pairExt (X := X ⊗ X) (Y := X ⊗ X)
  intro i j e a b
  subst n
  -- Fix each argument in turn so that we can apply pairExt to the other block.
  let U := ιTensorObj (X ⊗ X) (X ⊗ X) i j _ rfl ≫ left (i + j)
  let W := ιTensorObj (X ⊗ X) (X ⊗ X) i j _ rfl ≫ right (i + j)
  let L := TensorProduct.mk (ZMod 2) ((X ⊗ X).X i) ((X ⊗ X).X j)
  suffices eq : ModuleCat.ofHom (U.hom.comp (L.flip b)) =
      ModuleCat.ofHom (W.hom.comp (L.flip b)) from ConcreteCategory.congr_hom eq a
  apply pairExt (X := X) (Y := X)
  intro p q hp x y
  let a' := ιTensorObj X X p q i hp (x ⊗ₜ[ZMod 2] y)
  suffices eq : ModuleCat.ofHom (U.hom.comp (L a')) =
      ModuleCat.ofHom (W.hom.comp (L a')) from ConcreteCategory.congr_hom eq b
  apply pairExt (X := X) (Y := X)
  intro r s hr z w
  subst i
  subst j
  exact read_perm u g ![⟨p, x⟩, ⟨q, y⟩, ⟨r, z⟩, ⟨s, w⟩]

variable {m : SimplexCategory}

/-- The output action on simplex chains preserves four identical evaluations. -/
theorem identical_output (u : Reader (K.obj m)) (g : Exchange.S) (n : ℕ)
    (x : (T m).X n) :
    twice (twice u) n ((output g m).f n x) = twice (twice u) n x :=
  ConcreteCategory.congr_hom (twice_invariant u g n) x

/-- The inner, outer and middle swaps all preserve four identical evaluations. -/
theorem identical_swaps (u : Reader (K.obj m)) (n : ℕ) :
    (Swap.inner m).f n ≫ twice (twice u) n = twice (twice u) n ∧
    (Swap.outer m).f n ≫ twice (twice u) n = twice (twice u) n ∧
    (middle (K.obj m)).f n ≫ twice (twice u) n = twice (twice u) n := by
  rw [← output_a, ← output_b, ← Permutation.diagonal]
  exact ⟨twice_invariant u a n, twice_invariant u b n, twice_invariant u Exchange.t n⟩

open ShuffleWeight.Sum

/-- Extend a cochain by zero on every other homogeneous component. -/
def inDegree {d : ℕ} (u : X.X d ⟶ Exchange.R) : Reader X :=
  fun i => if h : i = d then h.symm ▸ u else 0

/-- The extension agrees with the cochain in its original degree. -/
theorem inDegree_self {d : ℕ} (u : X.X d ⟶ Exchange.R) :
    inDegree (X := X) u d = u := by simp [inDegree]

variable {N : ℕ}

/-- Evaluate the cut with inner degrees `s` and `t` and zero inner orientations.
The outer degree is `p + q - (s + t)`. Return zero when `s + t` exceeds `p + q`. -/
def cutValue (u : Reader (K.obj m)) (β : ⦋N⦌ ⟶ m) (p q s t : ℕ) : ZMod 2 :=
  if h : s + t ≤ p + q then
    twice (twice u) (p + q + N)
      (fourCut (p + q - (s + t)) s t (Nat.sub_add_cancel h) ((s + t - p : ℕ) : ZMod 2) 0 0 β)
  else 0

/-- Evaluate the prescription on a simplex by summing weighted cuts.
Permutation invariance removes both inner orientation bits in each cell. -/
theorem OnCuts.identical_cells {B : Nested complex} (hB : OnCuts B)
    (u : Reader (K.obj m)) (β : ⦋N⦌ ⟶ m) (p q : ℕ) :
    pairLeaf β (twice (twice u) (p + q + N)).hom (prescribed B (p + q) p) =
      ∑ s ∈ Finset.range (p + 1), ∑ t ∈ Finset.range (p + 1),
        weightedCell p q (cutValue u β p q) s t := by
  apply prescribed_cells
  intro k s t h _ _ _ x y
  rw [hB.pair_bits k s t h _ x y β _ (identical_output u _ _) (identical_output u _ _)]
  change twice (twice u) (p + q + N)
    (((B (p + q) k s t h ((s + t - p : ℕ) : ZMod 2) 0 0) (1 : ZMod 2)).val m N (leaf β)) = _
  rw [hB, cutValue, dite_eq_left (by omega)]
  have hk : p + q - (s + t) = k := by omega
  subst k
  rfl

end

end HigherToposTheory.WielandTower.FourOp.Specialize

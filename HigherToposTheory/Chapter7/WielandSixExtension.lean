module

public import HigherToposTheory.Chapter7.WielandSixLaw
public import HigherToposTheory.Chapter7.WielandSixValue
public import HigherToposTheory.Chapter7.WielandToggleExtension
import HigherToposTheory.Chapter7.WielandWalkDifferential

/-!
# Equivariant extension of the concrete nested cuts

The six faces and the values on simplex generators settle the compatibility
conditions. Restricting the resulting chain map to walks computes the
boundary of the weighted rows at every starting corner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum

/-- One equivariant chain map realizes all translated weighted shuffles. -/
theorem nested_extension :
    ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
      (∀ n p, image n p ≫ F.f n = prescribed fourNested n p) ∧
      (∀ n p g, (image n p ≫ (N (L g)).f n) ≫ F.f n = prescribed fourNested n p ≫ (rho g).f n) ∧
      ∀ n p v, (Walk.shuffle n p v ≫ (normalizedChainComplexMap inclusion R).f n) ≫ F.f n =
        prescribed fourNested n p ≫ (rho (embed v)).f n :=
  nested_onCuts.extension_translate nested_faces

/-- The horizontal and vertical contributions to the concrete prescription. -/
theorem nested_boundary (n p : ℕ) (hp : p ≤ n+1) :
    prescribed fourNested (n+1) p ≫ complex.d (n+1) n =
      (if p = 0 then 0 else prescribed fourNested n (p-1) ≫ (rho a).f n +
        prescribed fourNested n (p-1)) +
      (prescribed fourNested n p ≫ (rho b).f n + prescribed fourNested n p) :=
  ShuffleWeight.Sum.boundary fourNested rho nested_faces nested_onCuts.diagonal
    nested_onCuts.flip n p hp

/-- The weighted rows with outer bit given by the row index, translated to start at `v`. -/
noncomputable def nestedWalk (n p : ℕ) (v : Walk.V) : R ⟶ complex.X n :=
  (∑ i ∈ Finset.range (n-p+1), row fourNested n p i i) ≫ (rho (embed v)).f n

/-- The walk boundary holds even outside the support of the shuffle. -/
theorem nested_walk_boundary (n p : ℕ) (v : Walk.V) :
    nestedWalk (n+1) p v ≫ complex.d (n+1) n =
      (if p = 0 then 0 else nestedWalk n (p-1) (v + (1,0)) + nestedWalk n (p-1) v) +
      (nestedWalk n p (v + (0,1)) + nestedWalk n p v) := by
  obtain ⟨F, _, _, _, hv⟩ := nested_extension
  let G := normalizedChainComplexMap inclusion R ≫ F
  have h (k q : ℕ) (w : Walk.V) : nestedWalk k q w = Walk.shuffle k q w ≫ G.f k := by
    rw [nestedWalk, rows, ← hv, Category.assoc]
    rfl
  simp only [h]
  rw [Category.assoc, G.comm, ← Category.assoc, Walk.shuffle_boundary]
  split <;> simp only [Preadditive.add_comp, zero_add]

end HigherToposTheory.WielandTower.FourOp.Specialize

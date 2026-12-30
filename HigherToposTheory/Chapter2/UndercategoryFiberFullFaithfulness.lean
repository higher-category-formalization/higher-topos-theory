module

public import HigherToposTheory.Chapter2.UndercategoryFiberSkeletal
public import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness

/-!
# Fully faithful maps on strict undercategory fibers

[HTT Lemma 2.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=152)
(April 9, 2017, printed pp. 134–135, PDF pp. 152–153) compares the vertices under a
diagram `p : K ⟶ C` in the fiber over `x` with those under `p ≫ q` in the fiber over the
image of `x`. A fully faithful map `q` of quasicategories induces a homotopy equivalence
of these Kan complexes. The map `q` need not be an inner fibration, and `K` is arbitrary.

As in the printed proof, attaching cells and restricting a simplex to its final vertex
reduce the statement to diagrams on one vertex, where the fibers are left mapping spaces.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For a one-vertex diagram and any two composites that present the images of the two
points, the map of strict fibers has a simplicial homotopy inverse exactly when the
map of left mapping spaces between the underlying vertices does. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryPointFiberChange_iff
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (q : C ⟶ D)
    (a x : (Δ[0] : SSet.{u}) ⟶ C) {b y : (Δ[0] : SSet.{u}) ⟶ D}
    (hb : 𝟙 _ ≫ a ≫ q = b) (hy : x ≫ q = y) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberChange a (𝟙 _) q hb x hy) ↔
      HasSimplicialHomotopyInverse
        (leftMappingSpacePostcomp q (SSet.yonedaEquiv a) (SSet.yonedaEquiv x)) := by
  have h (z : (Δ[0] : SSet.{u}) ⟶ C) : ∃ v, z = SSet.const v :=
    ⟨SSet.yonedaEquiv z, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  obtain ⟨a, rfl⟩ := h a
  obtain ⟨x, rfl⟩ := h x
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  obtain rfl : SSet.const (q.app (op ⦋0⦌) a) = b := by rw [← hb, Category.id_comp, SSet.const_comp]
  obtain rfl : SSet.const (q.app (op ⦋0⦌) x) = y := by rw [← hy, SSet.const_comp]
  exact simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
    q a x

/-- **HTT Lemma 2.4.5.1.** For a fully faithful map `q` of quasicategories, a diagram `p` of
any shape and an object `x`, the comparison `C_{p/} ×_C {x} ⟶ D_{p ≫ q/} ×_D {q x}` has a
simplicial homotopy inverse. Both sides are Kan by `kanComplex_simplicialUndercategoryFiber`. -/
theorem SimplicialMap.IsFullyFaithful.hasSimplicialHomotopyInverse_undercategoryFiberPostcomp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : SimplicialMap.IsFullyFaithful q) (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp p q x) :=
  hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_points q x
    (fun a ↦ (hasSimplicialHomotopyInverse_simplicialUndercategoryPointFiberChange_iff q a x _ _).2
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
        q).1 hq _ _)) p

end HigherToposTheory

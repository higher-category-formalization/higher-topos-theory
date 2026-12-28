module

public import HigherToposTheory.Chapter7.WielandPermutationQuad

/-!
# Extensionality on homogeneous fourfold tensors

A chain map out of the paired fourfold tensor is determined by its values on
homogeneous quadruples. Thus a permutation determines the same map for every
decomposition into adjacent transpositions.
-/

public section

open CategoryTheory MonoidalCategory HomologicalComplex SSet
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Permutation
open Swap

variable {X Y : Target}

/-- Pure tensors in all bidegrees determine a map out of one total degree. -/
theorem pairExt {i : ℕ} {W : V} {u v : (X ⊗ Y).X i ⟶ W}
    (h : ∀ j k (e : j + k = i) (x : X.X j) (y : Y.X k),
      u (ιTensorObj X Y j k i e (x ⊗ₜ[ZMod 2] y)) =
      v (ιTensorObj X Y j k i e (x ⊗ₜ[ZMod 2] y))) : u = v := by
  apply mapBifunctor.hom_ext (K₁ := X) (K₂ := Y) (F := F) (c := c)
  intro j k e
  apply ModuleCat.hom_ext
  exact TensorProduct.ext' (h j k e)

/-- It suffices to compare chain maps on quadruples of homogeneous elements. -/
theorem fourExt {u v : Four X ⟶ Y} (h : ∀ x, push u (quad x) = push v (quad x)) :
    u = v := by
  ext n : 1
  apply pairExt (X := X ⊗ X) (Y := X ⊗ X)
  intro i j e a b
  subst n
  -- Fix each argument in turn so that we can apply pairExt to the other block.
  let U := ιTensorObj (X ⊗ X) (X ⊗ X) i j _ rfl ≫ u.f (i + j)
  let W := ιTensorObj (X ⊗ X) (X ⊗ X) i j _ rfl ≫ v.f (i + j)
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
  exact (Sigma.mk.inj (h ![⟨p, x⟩, ⟨q, y⟩, ⟨r, z⟩, ⟨s, w⟩])).2.eq

/-- Any two realizations of the same permutation agree. -/
theorem Does.unique {g : Exchange.S} {u v : Four X ⟶ Four X}
    (hu : Does g u) (hv : Does g v) : u = v :=
  fourExt fun x => (hu x).trans (hv x).symm

end HigherToposTheory.WielandTower.FourOp.Permutation

module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.HypercompletionWhitehead

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter7.HypercompletionExistence

/-!
# Inverse images of hypercomplete objects

Let `f : X ⟶ Y` be a geometric morphism of ∞-topoi. Its direct image `f_*` sends hypercomplete
objects to hypercomplete objects. The resulting functor `X^ ⟶ Y^` has a left exact left adjoint: a
geometric morphism from the hypercomplete ∞-topos `X^` to `Y` is the same as one from `X^` to `Y^`
([HTT Proposition 6.5.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687)).

* `GeometricMorphism.exists_inverseImage_hypercompletion`
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Inverse images of hypercomplete objects.** Let `f : X ⟶ Y` be a geometric morphism, and let
`G : X^ ⟶ Y^` be the restriction of `f_*` to the hypercomplete objects. Then `G` has a left exact
left adjoint. -/
theorem GeometricMorphism.exists_inverseImage_hypercompletion {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y)
    {G : (hypercompletion X : SSet.{u + 1}) ⟶ (hypercompletion Y : SSet.{u + 1})}
    (hG : G ≫ hypercompletionInclusion Y = hypercompletionInclusion X ≫ f.pushforward) :
    ∃ L, IsQuasicategoryLeftAdjoint L G ∧ IsLeftExact L := by
  let := f.sourceTopos.connectivityAmbient.quasicategory
  let := f.targetTopos.connectivityAmbient.quasicategory
  obtain ⟨R, hR⟩ := f.sourceTopos.exists_accessibleLeftExactLocalization_hypercompletion
  have := f.targetTopos.isIso_geometricFunctorsHypercompletionInclusion
    f.sourceTopos.isInfinityTopos_hypercompletion
    f.sourceTopos.hypercompletion_hypercompletion_eq_top
  let Φ := f.targetTopos.geometricFunctorsHypercompletionInclusion (hypercompletion X)
  have hz : functionSpaceVertexEquiv _ Y (hypercompletionInclusion X ≫ f.pushforward) ∈
      (geometricFunctors (hypercompletion X : SSet.{u + 1}) Y).obj (op ⦋0⦌) :=
    (functionSpaceVertexEquiv_mem_geometricFunctors_iff _).2 ⟨f.inverseImage ≫ R,
      isQuasicategoryLeftAdjoint_comp _ _ _ _ f.adjunction hR.adjunction,
      IsKappaLeftExact.comp f.leftExact hR.leftExact⟩
  obtain ⟨⟨w, hw⟩, hwz⟩ := ((CategoryTheory.isIso_iff_bijective (Φ.app (op ⦋0⦌))).1
    inferInstance).2 ⟨_, hz⟩
  obtain ⟨H, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective w
  have hH : functionSpaceVertexEquiv _ Y (H ≫ hypercompletionInclusion Y) =
      functionSpaceVertexEquiv _ Y (hypercompletionInclusion X ≫ f.pushforward) :=
    (functionSpaceVertexEquiv_post H _).symm.trans
      ((ConcreteCategory.congr_hom (congr_app
        (f.targetTopos.geometricFunctorsHypercompletionInclusion_ι _) (op ⦋0⦌)) ⟨_, hw⟩).symm.trans
          (congrArg Subtype.val hwz))
  obtain rfl : H = G := (cancel_mono (hypercompletionInclusion Y)).1
    (((functionSpaceVertexEquiv _ _).injective hH).trans hG.symm)
  exact (functionSpaceVertexEquiv_mem_geometricFunctors_iff H).1 hw

end HigherToposTheory

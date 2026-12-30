module

import HigherToposTheory.Chapter5.ProjectivePresheafSimplicialModel
import HigherToposTheory.Chapter2.OrdinalStraighteningQuillenEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Moving example for the simplicial projective model on simplicial presheaves

On the ordinal base `[2]`, the projective model structure on simplicial presheaves is
simplicial. We apply the pushout-product axiom to an arbitrary projective cofibration and
the inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` (a non-invertible anodyne extension), and to the
boundary inclusion `∂Δ[1] ⟶ Δ[1]` (a non-invertible monomorphism). We also read off the
pointwise tensors and cotensors with `Δ[1]`, and the fact that the coherent nerve of the
bifibrant simplicial presheaves on `[2]` is an ∞-category.
-/

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet MonoidalCategory
open HigherToposTheory HigherToposTheory.PresheafModels
open HigherToposTheory.OrdinalStraighteningQuillen (Base)
open scoped Simplicial

namespace HigherToposTheory.Examples.ProjectivePresheafSimplicialModel

noncomputable section

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory

/-- The ordinal base `[2]` as a small simplicial category. -/
abbrev B : SmallSimplicialCategory.{0} := Base.{0} 2

/-- The chosen tensors and cotensors on simplicial presheaves on `[2]`. -/
abbrev T := simplicialPresheafTensorCotensor B

/-- The tensor with `Δ[1]` is computed pointwise. -/
example (F : SimplicialPresheafDiagram B) (x : B) :
    ((T.tensor.obj F).obj Δ[1]).presheaf.value x = F.presheaf.value x ⊗ Δ[1] := rfl

/-- The cotensor with `Δ[1]` is the pointwise path object. -/
example (F : SimplicialPresheafDiagram B) (x : B) :
    ((T.cotensor.obj (Opposite.op Δ[1])).obj F).presheaf.value x =
      (ihom Δ[1]).obj (F.presheaf.value x) := rfl

/-- The pushout-product of any projective cofibration with the inner horn inclusion
`Λ[2, 1] ⟶ Δ[2]` is a projective trivial cofibration. -/
theorem pushoutProduct_horn_trivialCofibration :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    ∀ ⦃F G : SimplicialPresheafDiagram B⦄ (i : F ⟶ G), Cofibration i →
      trivialCofibrations (SimplicialPresheafDiagram B)
        (T.pushoutProduct i (horn.{0} 2 1).ι) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  intro F G i hi
  exact (simplicialPresheaf_isModelCompatible B).2 i _ hi inferInstance
    (Or.inr (anodyneExtensions.horn_ι 1))

/-- The pushout-product of any projective cofibration with the boundary inclusion
`∂Δ[1] ⟶ Δ[1]` is a projective cofibration. -/
theorem pushoutProduct_boundary_cofibration :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    ∀ ⦃F G : SimplicialPresheafDiagram B⦄ (i : F ⟶ G), Cofibration i →
      Cofibration (T.pushoutProduct i (boundary.{0} 1).ι) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  intro F G i hi
  exact (simplicialPresheaf_isModelCompatible B).1 i _ hi inferInstance

/-- The coherent nerve of bifibrant simplicial presheaves on `[2]` is an ∞-category. -/
example :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{0, 1, 0, 1} (SimplicialPresheafDiagram B))).Quasicategory :=
  bifibrantNerve_simplicialPresheafDiagram_quasicategory B

end

end HigherToposTheory.Examples.ProjectivePresheafSimplicialModel

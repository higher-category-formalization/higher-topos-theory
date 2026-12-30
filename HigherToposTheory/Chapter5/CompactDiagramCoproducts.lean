module

public import HigherToposTheory.Chapter5.CompactDiagramShapes
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {I : Type u}

/-- The product cone of diagram categories on a family of summands. Its
components are the original restrictions along the coproduct inclusions. -/
def isLimit_diagramCoproductFan {K : I → SSet.{u}} (C : SSet.{u}) :
    IsLimit (Fan.mk ((ihom (∐ K)).obj C)
      (fun i ↦ (pre (Sigma.ι K i)).app C)) := by
  let F := Discrete.functor K
  let G : I → SSet.{u} := fun i ↦ (ihom (K i)).obj C
  let c : Cocone F := Cofan.mk (∐ K) (Sigma.ι K)
  let e : Discrete.functor G ≅ (Discrete.opposite I).inverse ⋙ F.op ⋙ diagramCategories C :=
    Discrete.natIso (fun _ ↦ Iso.refl _)
  have hc : IsColimit c := coproductIsCoproduct K
  refine IsLimit.ofIsoLimit ((IsLimit.postcomposeInvEquiv e _).2
    (IsLimit.whiskerEquivalence (isLimit_diagramCategories_of_isColimit hc C)
      (Discrete.opposite I).symm)) (Cone.ext (Iso.refl _) ?_)
  intro i
  simp only [Iso.refl_hom]
  change (pre (Sigma.ι K i.as)).app C = (pre (Sigma.ι K i.as)).app C
  rfl

/-- Diagram categories take an actual simplicial coproduct to the product
of the corresponding diagram categories. -/
def diagramCoproductIso {K : I → SSet.{u}} (C : SSet.{u}) :
    (ihom (∐ K)).obj C ≅ ∏ᶜ (fun i ↦ (ihom (K i)).obj C) :=
  (isLimit_diagramCoproductFan C).conePointUniqueUpToIso (productIsProduct _)

@[reassoc]
theorem diagramCoproductIso_hom_π {K : I → SSet.{u}} (C : SSet.{u}) (i : I) :
    (diagramCoproductIso (K := K) C).hom ≫ Pi.π _ i = (pre (Sigma.ι K i)).app C :=
  (productIsProduct _).fac _ (Discrete.mk i)


end
end HigherToposTheory

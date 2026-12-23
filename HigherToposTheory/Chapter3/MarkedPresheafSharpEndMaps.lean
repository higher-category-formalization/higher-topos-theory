module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct

public section

open CategoryTheory Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

/-- Precomposition in the actual sharp end of marked diagrams. -/
def markedSharpEndPrecomp {F G : D} (f : F ⟶ G) (Z : D) :
    markedSharpDiagramEnd G Z ⟶ markedSharpDiagramEnd F Z :=
  let K := markedSharpDiagramEnd G Z
  (markedSharpEndFamilies F Z K).symm
    (markedScalarMap (sharp.obj K) f ≫ markedSharpEndFamilies G Z K (𝟙 K))

/-- Precomposition on the sharp end is precomposition on actual
sharply parametrized marked diagram maps. -/
private theorem markedSharpEndFamilies_precomp {F G : D} (f : F ⟶ G) (Z : D)
    {K : SSet.{u}} (t : K ⟶ markedSharpDiagramEnd G Z) :
    markedSharpEndFamilies F Z K (t ≫ markedSharpEndPrecomp f Z) =
      markedScalarMap (sharp.obj K) f ≫ markedSharpEndFamilies G Z K t := by
  let L := markedSharpDiagramEnd G Z
  let θ := markedSharpEndPrecomp f Z
  let a := markedSharpEndFamilies G Z L (𝟙 L)
  have h₀ : markedSharpEndFamilies F Z L θ = markedScalarMap (sharp.obj L) f ≫ a :=
    Equiv.apply_symm_apply _ _
  have h₁ := markedSharpEndFamilies_parameter G Z t (𝟙 L)
  rw [Category.comp_id] at h₁
  change markedSharpEndFamilies F Z K (t ≫ θ) =
    markedScalarMap (sharp.obj K) f ≫ markedSharpEndFamilies G Z K t
  rw [markedSharpEndFamilies_parameter, h₀, h₁, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ a) (markedScalarMap_comm (sharp.obj K) (sharp.map t) f).symm

/-- Postcomposition in the actual sharp end of marked diagrams. -/
def markedSharpEndPostcomp (F : D) {Y Z : D} (p : Y ⟶ Z) :
    markedSharpDiagramEnd F Y ⟶ markedSharpDiagramEnd F Z :=
  let K := markedSharpDiagramEnd F Y
  (markedSharpEndFamilies F Z K).symm (markedSharpEndFamilies F Y K (𝟙 K) ≫ p)

/-- Postcomposition on the sharp end is postcomposition on actual
sharply parametrized marked diagram maps. -/
theorem markedSharpEndFamilies_postcomp (F : D) {Y Z : D} (p : Y ⟶ Z)
    {K : SSet.{u}} (t : K ⟶ markedSharpDiagramEnd F Y) :
    markedSharpEndFamilies F Z K (t ≫ markedSharpEndPostcomp F p) =
      markedSharpEndFamilies F Y K t ≫ p := by
  let L := markedSharpDiagramEnd F Y
  let θ := markedSharpEndPostcomp F p
  have h₀ : markedSharpEndFamilies F Z L θ = markedSharpEndFamilies F Y L (𝟙 L) ≫ p :=
    Equiv.apply_symm_apply _ _
  have h₁ := markedSharpEndFamilies_parameter F Y t (𝟙 L)
  rw [Category.comp_id] at h₁
  change markedSharpEndFamilies F Z K (t ≫ θ) = markedSharpEndFamilies F Y K t ≫ p
  rw [markedSharpEndFamilies_parameter, h₀, h₁, Category.assoc]

/-- The actual sharp end is contravariantly functorial in the source. -/
def markedSharpEndSourceFunctor (Z : D) : Dᵒᵖ ⥤ SSet.{u} where
  obj F := markedSharpDiagramEnd F.unop Z
  map f := markedSharpEndPrecomp f.unop Z
  map_id F := by
    apply (markedSharpEndFamilies F.unop Z (markedSharpDiagramEnd F.unop Z)).injective
    change markedSharpEndFamilies F.unop Z _ (markedSharpEndPrecomp (𝟙 F.unop) Z) =
      markedSharpEndFamilies F.unop Z _ (𝟙 _)
    nth_rw 1 [← Category.id_comp (markedSharpEndPrecomp (𝟙 F.unop) Z)]
    rw [markedSharpEndFamilies_precomp, markedScalarMap_id, Category.id_comp]
  map_comp {F G H} f g := by
    apply (markedSharpEndFamilies H.unop Z (markedSharpDiagramEnd F.unop Z)).injective
    change markedSharpEndFamilies H.unop Z _ (markedSharpEndPrecomp (g.unop ≫ f.unop) Z) =
      markedSharpEndFamilies H.unop Z _ (markedSharpEndPrecomp f.unop Z ≫ markedSharpEndPrecomp g.unop Z)
    nth_rw 1 [← Category.id_comp (markedSharpEndPrecomp (g.unop ≫ f.unop) Z)]
    rw [markedSharpEndFamilies_precomp, markedSharpEndFamilies_precomp,
      ← Category.id_comp (markedSharpEndPrecomp f.unop Z), markedSharpEndFamilies_precomp,
      markedScalarMap_comp, Category.assoc]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

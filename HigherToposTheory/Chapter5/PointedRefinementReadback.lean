module

public import HigherToposTheory.Chapter5.CoherentPointedReindexing
public import HigherToposTheory.Chapter4.SpacesCompositionPrisms

/-! The strict point-composition triangle can be prescribed at a refinement. -/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.CoherentPointedReindexing

universe u w

noncomputable section

private abbrev point := (Δ[0] : SSet.{w})

private def triangleChart :
    simplicialJoin (simplicialJoin point.{w} point.{w}) point.{w} ⟶ (Δ[2] : SSet.{w}) :=
  simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 _) ≫
    (simplicialJoinStdIso 1 0).hom

private theorem triangleChart_base :
    simplicialJoinInl (simplicialJoin point.{w} point.{w}) point.{w} ≫ triangleChart =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
  rw [triangleChart, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinStdIso_inl]
  congr 1
  exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ =
    SimplexCategory.δ (2 : Fin 3))

private theorem triangleChart_side (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 point.{w}) ≫ (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  have hi : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
  have h := simplicialJoinStdIso_naturality.{w}
    (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, hi] at h
  exact h

private theorem triangleChart_right :
    simplicialJoinBifunctor.map (simplicialJoinInr point.{w} point.{w} ×ₘ 𝟙 point.{w}) ≫
      triangleChart = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
  rw [triangleChart, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
    simplicialJoinStdIso_inr]
  rw [show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
  exact triangleChart_side 0

private theorem triangleChart_left :
    simplicialJoinBifunctor.map (simplicialJoinInl point.{w} point.{w} ×ₘ 𝟙 point.{w}) ≫
      triangleChart = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
  rw [triangleChart, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
    simplicialJoinStdIso_inl]
  rw [show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
  exact triangleChart_side 1

/-- Read the edge associated to a Kan map in the join chart of two vertices. -/
def kanEdgeJoin {A B : KanCat.{u}} (f : A ⟶ B) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ spaces.{u} :=
  (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge

variable {I : SSet.{u + 1}} {F : I ⟶ spaces.{u}}
  {v : (Δ[0] : SSet.{u + 1}) ⟶ I}

/-- Keep the strict composite of the chosen point and the coefficient edge at
the specified refinement, while extending to a diagram on the entire undercategory. -/
theorem exists_pointedDiagram_strict_readback (p : Basepoint F v)
    (r : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory v)
    {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D)
    (hf : p.edge = kanEdgeJoin f)
    (hg : (simplicialUndercategoryHomEquiv v _ r).val ≫ F = kanEdgeJoin g) :
    ∃ l : Lift p, (simplicialUndercategoryHomEquiv onePointSpaceVertex _
        (r ≫ pointedDiagram p l)).val = kanEdgeJoin (f ≫ g) := by
  let s := SSet.yonedaEquiv.symm (spacesTriangleOfHom f g).simplex
  have face (i : Fin 3) (e : spaces.{u} _⦋1⦌)
      (he : (spaces.{u}).δ i (spacesTriangleOfHom f g).simplex = e) :
      stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv s = _ from Equiv.apply_symm_apply _ _,
      Equiv.apply_symm_apply]
    exact he
  have hb : simplicialJoinInl _ point.{u + 1} ≫ (triangleChart ≫ s) = p.edge := by
    rw [← Category.assoc, triangleChart_base, Category.assoc, hf, kanEdgeJoin,
      face 2 _ (spacesTriangleOfHom f g).d₂]
  let t := (simplicialUndercategoryHomEquiv p.edge point.{u + 1}).symm ⟨triangleChart ≫ s, hb⟩
  have htChart : (simplicialUndercategoryHomEquiv p.edge _ t).val = triangleChart ≫ s :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have ht : t ≫ forgetSource p = r ≫ simplicialUndercategoryPostcomp v F := by
    apply (simplicialUndercategoryHomEquiv (v ≫ F) point.{u + 1}).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, forgetSource,
      simplicialUndercategoryHomEquiv_change, Category.comp_id, htChart, ← Category.assoc,
      triangleChart_right, Category.assoc, hg, kanEdgeJoin, face 0 _ (spacesTriangleOfHom f g).d₀]
  obtain ⟨l, hl⟩ := exists_lift_at p r t ht
  refine ⟨l, ?_⟩
  rw [pointedDiagram_readback, hl, htChart, ← Category.assoc, triangleChart_left, Category.assoc,
    kanEdgeJoin, face 1 _ (spacesTriangleOfHom f g).d₁]

end

end HigherToposTheory.CoherentPointedReindexing

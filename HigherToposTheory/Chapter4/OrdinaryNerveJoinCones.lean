module

public import HigherToposTheory.Chapter4.OrdinaryNerveCones
public import HigherToposTheory.Chapter1.NerveJoin
import all HigherToposTheory.Chapter4.OrdinaryNerveCones
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Cone diagrams given by functors on a categorical join

A functor `W : [0] ⋆ J ⥤ C` is an ordinary cone over its restriction to `J` (`joinCone W`). Its
nerve, read on `Δ⁰ ⋆ N(J) ≅ N([0] ⋆ J)`, is the cone diagram of that cone
(`nerveConeDiagram_joinCone`). So it is a Book limit diagram exactly when the cone is a limit
(`isLimitDiagram_nerveJoin_iff`). The proof checks the cone point, the restriction and the legs
against `eq_nerveConeDiagram`; it reads the body of `ordinaryNerveConeLeg` through `import all`
of `OrdinaryNerveCones`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {J C : Type u} [SmallCategory J] [SmallCategory C]

/-- The cone over the restriction of `W : [0] ⋆ J ⥤ C` to `J`, with cone point the value at the
first factor and legs the values on the edges of the join. -/
@[expose, simps]
def joinCone (W : Join (ULift.{u} (Fin 1)) J ⥤ C) : Cone (Join.inclRight _ J ⋙ W) where
  pt := W.obj (Join.left (ULift.up 0))
  π :=
    { app := fun j ↦ W.map (Join.edge (ULift.up 0) j)
      naturality := fun j _ g ↦ (Category.id_comp _).trans
        (W.map_comp (Join.edge (ULift.up 0) j) ((Join.inclRight _ J).map g)) }

private theorem inl_nerveJoinIso_inv (A B : Type u) [SmallCategory A] [SmallCategory B] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclLeft A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl A B

private theorem inr_nerveJoinIso_inv (A B : Type u) [SmallCategory A] [SmallCategory B] :
    simplicialJoinInr _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclRight A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr A B

/-- The cone diagram of `joinCone W` is the nerve of `W`, read on `Δ⁰ ⋆ N(J) ≅ N([0] ⋆ J)`. -/
theorem nerveConeDiagram_joinCone (W : Join (ULift.{u} (Fin 1)) J ⥤ C) :
    nerveConeDiagram (joinCone W) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve J)) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) J).inv ≫ nerveMap W := by
  refine (eq_nerveConeDiagram _ _ ?_ ?_ ?_).symm
  · rw [reassoc_of% simplicialJoinInl_naturality, reassoc_of% inl_nerveJoinIso_inv]
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    exact ComposableArrows.ext₀ rfl
  · rw [reassoc_of% simplicialJoinInr_naturality, Category.id_comp,
      reassoc_of% inr_nerveJoinIso_inv]
    rfl
  · intro i
    -- `ordinaryNerveConeLeg` is not exposed; the `change` unfolds its body through `import all`.
    have h : ordinaryNerveConeLeg i ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve J)) ≫
          (nerveJoinIso (ULift.{u} (Fin 1)) J).inv =
        SSet.yonedaEquiv.symm
          (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : ULift.{u} (Fin 1)) i)) := by
      change (SSet.yonedaEquiv.symm
          (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : ULift.{u} (Fin 1)) i)) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) J).hom ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve J))) ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve J)) ≫
          (nerveJoinIso (ULift.{u} (Fin 1)) J).inv = _
      rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, prod_comp, Iso.inv_hom_id,
        Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id, Category.comp_id]
    rw [reassoc_of% h]
    exact (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((nerveMap W).app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans
        (nerveMap_app_mk₁ W _))

/-- The nerve of a functor `W : [0] ⋆ J ⥤ C`, read on `Δ⁰ ⋆ N(J)`, is a Book limit diagram
exactly when `joinCone W` is a limit cone. -/
theorem isLimitDiagram_nerveJoin_iff (W : Join (ULift.{u} (Fin 1)) J ⥤ C) :
    IsLimitDiagram
        (simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve J)) ≫
          (nerveJoinIso (ULift.{u} (Fin 1)) J).inv ≫ nerveMap W) ↔
      Nonempty (IsLimit (joinCone W)) := by
  rw [← nerveConeDiagram_joinCone]
  exact isLimitDiagram_nerveConeDiagram_iff _

end

end HigherToposTheory

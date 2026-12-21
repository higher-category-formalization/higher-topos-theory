module

public import HigherToposTheory.Chapter4.OrdinaryNerveCones
public import HigherToposTheory.Chapter1.NerveJoin
import all HigherToposTheory.Chapter4.OrdinaryNerveCones
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Cone diagrams given by functors on a categorical join

A functor `W : [0] ⋆ J ⥤ C` is an ordinary cone over its restriction to `J` (`joinCone W`). Its
nerve, read on `Δ⁰ ⋆ N(J) ≅ N([0] ⋆ J)`, is the cone diagram of that cone
(`nerveConeDiagram_joinCone`). So it is a Book limit diagram exactly when the cone is a limit
(`isLimitDiagram_nerveJoin_iff`).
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
      naturality := fun j k g ↦ by
        exact (Category.id_comp _).trans
          (W.map_comp (Join.edge (ULift.up 0) j) ((Join.inclRight _ J).map g)) }

/-- Two functors are equal when they agree on every arrow, read as a `1`-simplex of the nerve. -/
private theorem functor_eq_of_mk₁ {D E : Type u} [SmallCategory D] [SmallCategory E]
    {H G : D ⥤ E}
    (h : ∀ {x y : D} (m : x ⟶ y),
      ComposableArrows.mk₁ (H.map m) = ComposableArrows.mk₁ (G.map m)) : H = G := by
  have h' {x y : D} (m : x ⟶ y) : Arrow.mk (H.map m) = Arrow.mk (G.map m) :=
    congrArg ComposableArrows.arrowEquiv (h m)
  refine CategoryTheory.Functor.ext (fun x ↦ ((Arrow.mk_eq_mk_iff _ _).1 (h' (𝟙 x))).1) ?_
  intro x y m
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h' m)
  exact e

private theorem nerveMap_comp {A D E : Type u} [SmallCategory A] [SmallCategory D]
    [SmallCategory E] (F : A ⥤ D) (G : D ⥤ E) : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  rfl

private theorem nerveMap_injective {D E : Type u} [SmallCategory D] [SmallCategory E]
    {H G : D ⥤ E} (h : nerveMap H = nerveMap G) : H = G :=
  (ordinaryNerveMapEquiv D E).injective h

/-- `N([0] ⋆ J) ≅ Δ⁰ ⋆ N(J)`. -/
private def leftConeNerveIso (J : Type u) [SmallCategory J] :
    nerve (Join conePoint.{u} J) ≅ simplicialJoin (Δ[0] : SSet.{u}) (nerve J) :=
  nerveJoinIso conePoint.{u} J ≪≫
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u} 0).symm.prod (Iso.refl _))

private theorem inclRight_leftConeNerveIso :
    nerveMap (Join.inclRight conePoint.{u} J) ≫ (leftConeNerveIso J).hom =
      simplicialJoinInr _ _ := by
  change nerveMap _ ≫ (nerveJoinIso conePoint.{u} J).hom ≫
    simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve J)) = _
  rw [reassoc_of% conePoint_nerveJoinIso_inr, simplicialJoinInr_naturality, Category.id_comp]

private theorem inclLeft_leftConeNerveIso :
    nerveMap (Join.inclLeft conePoint.{u} J) ≫ (leftConeNerveIso J).hom =
      (SSet.stdSimplex.isoNerve.{u} 0).inv ≫ simplicialJoinInl _ _ := by
  change nerveMap _ ≫ (nerveJoinIso conePoint.{u} J).hom ≫
    simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve J)) = _
  rw [reassoc_of% conePoint_nerveJoinIso_inl, simplicialJoinInl_naturality]

/-- The cone diagram of `joinCone W` is the nerve of `W`, read on `Δ⁰ ⋆ N(J) ≅ N([0] ⋆ J)`. -/
theorem nerveConeDiagram_joinCone (W : Join (ULift.{u} (Fin 1)) J ⥤ C) :
    nerveConeDiagram (joinCone W) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve J)) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) J).inv ≫ nerveMap W := by
  obtain ⟨H, hH⟩ := (ordinaryNerveMapEquiv _ C).surjective
    ((leftConeNerveIso J).hom ≫ nerveConeDiagram (joinCone W))
  change nerveMap H = _ at hH
  suffices hHW : H = W by
    rw [← cancel_epi (leftConeNerveIso J).hom, ← hH, hHW]
    change _ = ((nerveJoinIso conePoint.{u} J).hom ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve J))) ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve J)) ≫
          (nerveJoinIso conePoint.{u} J).inv ≫ nerveMap W
    rw [Category.assoc, ← Functor.map_comp_assoc, prod_comp, Iso.inv_hom_id, Category.id_comp,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  have hR : Join.inclRight _ J ⋙ H = Join.inclRight _ J ⋙ W := by
    apply nerveMap_injective
    rw [nerveMap_comp, hH, reassoc_of% inclRight_leftConeNerveIso,
      nerveConeDiagram_inr]
  have hL : Join.inclLeft _ J ⋙ H = Join.inclLeft _ J ⋙ W := by
    apply nerveMap_injective
    rw [nerveMap_comp, hH, reassoc_of% inclLeft_leftConeNerveIso,
      nerveConeDiagram_inl]
    refine Eq.trans (congrArg _ (nerveVertex_eq _).symm) ?_
    rw [Iso.inv_hom_id_assoc]
    congr 1
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
    · obtain rfl : x = ULift.up 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : x = ULift.up 0 := Subsingleton.elim _ _
      obtain rfl : y = ULift.up 0 := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp
  apply functor_eq_of_mk₁
  intro x y m
  induction m using Join.homInduction with
  | left x y f => exact congrArg (fun F ↦ ComposableArrows.mk₁ (F.map f)) hL
  | right x y f => exact congrArg (fun F ↦ ComposableArrows.mk₁ (F.map f)) hR
  | edge x j =>
    obtain rfl : x = ULift.up 0 := Subsingleton.elim _ _
    have hl : SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) j)) ≫
          (leftConeNerveIso J).hom = ordinaryNerveConeLeg j := rfl
    have e1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) j)) ≫ nerveMap H) =
          ComposableArrows.mk₁ (H.map (Join.edge (ULift.up 0) j)) :=
      (SSet.yonedaEquiv_comp _ _).trans
        ((congrArg ((nerveMap H).app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans
          (nerveMap_app_mk₁ H _))
    have e2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) j)) ≫ nerveMap H) =
          SSet.yonedaEquiv (ordinaryNerveConeLeg j ≫ nerveConeDiagram (joinCone W)) := by
      rw [hH, ← Category.assoc, hl]
    exact e1.symm.trans (e2.trans (nerveConeDiagram_leg _ _))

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

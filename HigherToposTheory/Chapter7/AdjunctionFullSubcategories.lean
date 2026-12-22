module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport

/-!
# Restriction of an adjunction to full subcategories of the source and of the target

Let `f : C ⟶ D` be left adjoint to `g : D ⟶ C`, and let `W` and `W'` be full subcategories of `C`
and `D` such that `f` maps `W` to `W'` and `g` maps `W'` to `W`. Then the functors `W ⟶ W'` and
`W' ⟶ W` given by `f` and `g` are adjoint. The unit is the restriction of the original unit. The
case in which `W'` is all of `D` is in `Chapter7/AdjunctionRestriction.lean`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "preHom" => eHomWhiskerRight SimplicialGeometricHomotopyCategory

/-- A homotopy between maps to a full subcategory can be constructed in the ambient ∞-category. -/
private theorem exists_fullSubcategoryHomotopy {K C : SSet.{u}}
    {W : ObjectProperty C.HomotopyCategory} {f g : K ⟶ (fullSubcategory C W : SSet.{u})}
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : SSet.ι₀ ≫ H = f ≫ (fullSubcategory C W).ι)
    (h₁ : SSet.ι₁ ≫ H = g ≫ (fullSubcategory C W).ι) :
    ∃ θ : SSet.Homotopy f g, θ.h ≫ (fullSubcategory C W).ι = H := by
  have hS : Subcomplex.range H ≤ fullSubcategory C W := by
    refine range_le_fullSubcategory_of_vertices _ _ ?_
    rintro ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x ▸
        (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) x).2
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x ▸
        (mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) x).2
  refine ⟨simplicialHomotopyOfCylinder (Subcomplex.lift H hS) ?_ ?_, Subcomplex.lift_ι H hS⟩
  · rw [← cancel_mono (fullSubcategory C W).ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [← cancel_mono (fullSubcategory C W).ι, Category.assoc, Subcomplex.lift_ι, h₁]

/-- `preHom_map` with arbitrary names for the images of the objects. -/
private theorem preHom_homotopyHomMap {A C : SSet.{u}} (i : A ⟶ C) {x z : A _⦋0⦌} (e : Edge x z)
    (t : A _⦋0⦌) {z' t' : C _⦋0⦌} (hz : i.app (op ⦋0⦌) z = z') (ht : i.app (op ⦋0⦌) t = t')
    (e' : Edge (i.app (op ⦋0⦌) x) z') (he : (e.map i).edge = e'.edge) :
    preHom (eEdge e) (eVertex A t) ≫ homotopyHomMap i (x := x) (y := t) rfl ht =
      homotopyHomMap i (x := z) (y := t) hz ht ≫ preHom (eEdge e') (eVertex C t') := by
  subst hz ht
  obtain rfl : e.map i = e' := Edge.ext he
  exact preHom_map i e t

/-- **Restriction of an adjunction to full subcategories.** Let `f` be left adjoint to `g`, and let
`f₀` and `g₀` be the functors which they induce between full subcategories `W` and `W'`. Then `f₀`
is left adjoint to `g₀`. -/
theorem IsQuasicategoryLeftAdjoint.fullSubcategories {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g)
    {W : ObjectProperty C.HomotopyCategory} {W' : ObjectProperty D.HomotopyCategory}
    {f₀ : (fullSubcategory C W : SSet.{u}) ⟶ (fullSubcategory D W' : SSet.{u})}
    {g₀ : (fullSubcategory D W' : SSet.{u}) ⟶ (fullSubcategory C W : SSet.{u})}
    (hf : f₀ ≫ (fullSubcategory D W').ι = (fullSubcategory C W).ι ≫ f)
    (hg : g₀ ≫ (fullSubcategory C W).ι = (fullSubcategory D W').ι ≫ g) :
    IsQuasicategoryLeftAdjoint f₀ g₀ := by
  let : (fullSubcategory C W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (fullSubcategory D W' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory C W).ι
  let i' := (fullSubcategory D W').ι
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  let K : (fullSubcategory C W : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := i ▷ Δ[1] ≫ η.h
  have hK₀ : SSet.ι₀ ≫ K = 𝟙 _ ≫ i := by
    have h : SSet.ι₀ ≫ K = i ≫ SSet.ι₀ ≫ η.h := rfl
    rw [h, η.h₀, Category.comp_id, Category.id_comp]
  have hK₁ : SSet.ι₁ ≫ K = (f₀ ≫ g₀) ≫ i := by
    have h : SSet.ι₁ ≫ K = i ≫ SSet.ι₁ ≫ η.h := rfl
    rw [h, η.h₁, Category.assoc, hg, reassoc_of% hf]
  obtain ⟨θ, hθ⟩ := exists_fullSubcategoryHomotopy K hK₀ hK₁
  let θ : AdjunctionUnitTransformation f₀ g₀ := θ
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨θ, ?_⟩
  refine θ.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  -- The images in `D` and in `C` of the objects which occur.
  have hfx : i'.app (op ⦋0⦌) (f₀.app (op ⦋0⦌) x) = f.app (op ⦋0⦌) (i.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) x
  have hgy : i.app (op ⦋0⦌) (g₀.app (op ⦋0⦌) y) = g.app (op ⦋0⦌) (i'.app (op ⦋0⦌) y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) y
  have hgfx : i.app (op ⦋0⦌) (g₀.app (op ⦋0⦌) (f₀.app (op ⦋0⦌) x)) =
      g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (i.app (op ⦋0⦌) x)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) (f₀.app (op ⦋0⦌) x)).trans
      (congrArg (g.app (op ⦋0⦌)) hfx)
  have h := η.isUnit_iff_isIso_geometricHomMap.1 hη (i.app (op ⦋0⦌) x) (i'.app (op ⦋0⦌) y)
  have hcomp : ((θ.component x).map i).edge = (η.component (i.app (op ⦋0⦌) x)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda,
      AdjunctionUnitTransformation.component_yoneda, Category.assoc, hθ]
    exact congrArg (· ≫ η.h) (intervalEdge_whisker i x)
  have h₁ : IsIso (homotopyHomMap i (x := x) (y := g₀.app (op ⦋0⦌) y) rfl hgy) := by
    generalize g.app (op ⦋0⦌) (i'.app (op ⦋0⦌) y) = w at hgy
    subst hgy
    exact isIso_hMap_of_fullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x _
  have h₂ : IsIso (homotopyHomMap i' (x := f₀.app (op ⦋0⦌) x) (y := y) hfx rfl) := by
    generalize f.app (op ⦋0⦌) (i.app (op ⦋0⦌) x) = w at hfx
    subst hfx
    exact isIso_hMap_of_fullyFaithful i' (isFullyFaithful_fullSubcategory_ι _) _ y
  have key : θ.geometricHomMap x y ≫
      homotopyHomMap i (x := x) (y := g₀.app (op ⦋0⦌) y) rfl hgy =
        homotopyHomMap i' (x := f₀.app (op ⦋0⦌) x) (y := y) hfx rfl ≫
          η.geometricHomMap (i.app (op ⦋0⦌) x) (i'.app (op ⦋0⦌) y) := by
    rw [AdjunctionUnitTransformation.geometricHomMap,
      AdjunctionUnitTransformation.geometricHomMap, Category.assoc]
    refine (congrArg (_ ≫ ·) (preHom_homotopyHomMap i (θ.component x) (g₀.app (op ⦋0⦌) y) hgfx hgy
      (η.component (i.app (op ⦋0⦌) x)) hcomp)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
      (Category.assoc _ _ _))
    exact (homotopyHomMap_comp g₀ i _ hg rfl rfl hgfx hgy
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _ ▸ hgfx)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _ ▸ hgy)).trans
      (homotopyHomMap_comp i' g _ rfl hfx rfl rfl rfl _ _).symm
  refine (isIso_comp_right_iff _
    (homotopyHomMap i (x := x) (y := g₀.app (op ⦋0⦌) y) rfl hgy)).1 ?_
  rw [key]
  infer_instance

end

end HigherToposTheory

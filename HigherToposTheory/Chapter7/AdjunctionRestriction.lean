module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import all HigherToposTheory.Chapter7.KSheafRestriction

/-!
# Restriction of an adjunction to a full subcategory

Let `f : C ⟶ D` be left adjoint to `g : D ⟶ C`, and let `W` be a full subcategory of `C` which
contains the values of `g`. Then the restriction of `f` to `W` is left adjoint to `g`, regarded as a
functor from `D` to `W`. The unit is the restriction of the original unit.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **Restriction of an adjunction to a full subcategory of the source.** Let `f` be left adjoint to
`g'` followed by the inclusion of a full subcategory `W`. Then `f` restricted to `W` is left adjoint
to `g'`. -/
theorem IsQuasicategoryLeftAdjoint.restrict {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {W : ObjectProperty C.HomotopyCategory}
    {g : D ⟶ (fullSubcategory C W : SSet.{u})}
    (adj : IsQuasicategoryLeftAdjoint f (g ≫ (fullSubcategory C W).ι)) :
    IsQuasicategoryLeftAdjoint ((fullSubcategory C W).ι ≫ f) g := by
  let : (fullSubcategory C W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory C W).ι
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  let K : (fullSubcategory C W : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := i ▷ Δ[1] ≫ η.h
  have hK₀ : SSet.ι₀ ≫ K = 𝟙 _ ≫ i := by
    have h : SSet.ι₀ ≫ K = i ≫ SSet.ι₀ ≫ η.h := rfl
    rw [h, η.h₀, Category.comp_id, Category.id_comp]
  have hK₁ : SSet.ι₁ ≫ K = ((i ≫ f) ≫ g) ≫ i := by
    have h : SSet.ι₁ ≫ K = i ≫ SSet.ι₁ ≫ η.h := rfl
    rw [h, η.h₁, Category.assoc, Category.assoc]
  let θ : AdjunctionUnitTransformation (i ≫ f) g :=
    fullSubcategoryHomotopy (S := fullSubcategory C W) rfl (simplicialHomotopyOfCylinder K hK₀ hK₁)
  have hθ : θ.h ≫ i = K := fullSubcategoryHomotopy_ι (S := fullSubcategory C W) rfl _
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨θ, ?_⟩
  refine θ.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  have h := η.isUnit_iff_isIso_geometricHomMap.1 hη (i.app (op ⦋0⦌) x) y
  have hcomp : (θ.component x).map i = η.component (i.app (op ⦋0⦌) x) := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda,
      AdjunctionUnitTransformation.component_yoneda, Category.assoc, hθ]
    exact congrArg (· ≫ η.h) (intervalEdge_whisker i x)
  have := isIso_hMap_of_fullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x
    (g.app (op ⦋0⦌) y)
  have key : θ.geometricHomMap x y ≫
      homotopyHomMap i (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl =
        η.geometricHomMap (i.app (op ⦋0⦌) x) y := by
    rw [AdjunctionUnitTransformation.geometricHomMap,
      AdjunctionUnitTransformation.geometricHomMap, Category.assoc]
    refine (congrArg (_ ≫ ·) (preHom_map i (θ.component x) (g.app (op ⦋0⦌) y))).trans ?_
    rw [hcomp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (homotopyHomMap_comp g i _ rfl rfl rfl rfl rfl rfl rfl))
  refine (isIso_comp_right_iff _ (homotopyHomMap i (x := x) (y := g.app (op ⦋0⦌) y) rfl rfl)).1 ?_
  rwa [key]

end

end HigherToposTheory

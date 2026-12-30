module

import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SliceGraph
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.AdjunctionFullSubcategories

/-!
# The slice unit on the strict pushout model

HTT 6.3.5.13 (b″), p. 625. For the shift comparison of Keima Akasaka
(@Yonoha), Hub #4060 comment 8021263839, keep the specified unit when
passing to the model of Remark 6.3.5.8.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open SliceClassification

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sliceUnitLift {X M : SSet.{u + 1}} {U : X _⦋0⦌}
    [X.Quasicategory] [M.Quasicategory] [(sliceOver U).Quasicategory]
    {p : X ⟶ sliceOver U} (t : M ⟶ sliceOver U) (ht : trivialKanFibrations t)
    (i : X ⟶ M) (hit : i ≫ t = p)
    (η : AdjunctionUnitTransformation (sliceProj U) p) (hη : η.IsUnit) :
    ∃ η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i,
      η'.h ≫ t = t ▷ Δ[1] ≫ η.h ∧ η'.IsUnit := by
  subst p
  have htl : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp t := by
    rw [SSet.rlp_monomorphisms]
    exact ht
  -- Prescribe both ends of the lifted cylinder.
  let j := coprod.desc (SSet.ι₀ (X := M)) (SSet.ι₁ (X := M))
  have hj : Mono j := mono_coprod_desc_const_endpoints M Δ[1] fun h ↦ by
    simpa using stdSimplex.obj₀Equiv.symm.injective h
  have : HasLiftingProperty j t := htl j hj
  have sq : CommSq (coprod.desc (𝟙 M) ((t ≫ sliceProj U) ≫ i)) j t
      (t ▷ Δ[1] ≫ η.h) := by
    constructor
    apply coprod.hom_ext
    · simp only [j, ← Category.assoc, coprod.inl_desc,
        SSet.ι₀_comp, Category.assoc t SSet.ι₀, η.h₀, Category.comp_id, Category.id_comp]
    · simp only [j, ← Category.assoc, coprod.inr_desc,
        SSet.ι₁_comp, Category.assoc t SSet.ι₁, η.h₁]
  let θ : AdjunctionUnitTransformation (t ≫ sliceProj U) i :=
    simplicialHomotopyOfCylinder sq.lift
      (by simpa only [j, coprod.inl_desc_assoc, coprod.inl_desc] using
        congrArg (coprod.inl ≫ ·) sq.fac_left)
      (by simpa only [j, coprod.inr_desc_assoc, coprod.inr_desc] using
        congrArg (coprod.inr ≫ ·) sq.fac_left)
  have hθ : θ.h ≫ t = t ▷ Δ[1] ≫ η.h := sq.fac_right
  refine ⟨θ, hθ, ?_⟩
  have ht' : SimplicialMap.IsFullyFaithful t :=
    ((SimplicialMap.isGeometricEquivalence_iff t).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences t).2
        (categoricalEquivalence_of_rlp_monomorphisms htl))).1
  refine θ.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  have he : (θ.component x).map t = η.component (t.app (op ⦋0⦌) x) := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda, Category.assoc, hθ,
      ← Category.assoc, intervalEdge_whiskerRight_ι, AdjunctionUnitTransformation.component_yoneda]
  -- Full faithfulness makes the postcomposition on mapping spaces invertible.
  have := isIso_hMap_of_fullyFaithful t ht' x (i.app (op ⦋0⦌) y)
  apply (isIso_comp_right_iff _ (homotopyHomMap t (x := x) (y := i.app (op ⦋0⦌) y) rfl rfl)).1
  have key : θ.geometricHomMap x y ≫ homotopyHomMap t (x := x) (y := i.app (op ⦋0⦌) y) rfl rfl =
      η.geometricHomMap (t.app (op ⦋0⦌) x) y := by
    rw [AdjunctionUnitTransformation.geometricHomMap,
      AdjunctionUnitTransformation.geometricHomMap, Category.assoc]
    refine (congrArg (_ ≫ ·) (preHom_map t (θ.component x) (i.app (op ⦋0⦌) y))).trans ?_
    rw [he, ← Category.assoc]
    exact congrArg (· ≫ _) (homotopyHomMap_comp i t _ rfl
      (x := (t ≫ sliceProj U).app (op ⦋0⦌) x) (y := y) rfl rfl rfl rfl rfl rfl)
  rw [key]
  exact η.isIso_geometricHomMap hη _ _

end HigherToposTheory.ShiftSection

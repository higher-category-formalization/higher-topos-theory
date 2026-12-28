module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter5.CoherentPointedReindexing
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSliceFiltered
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter5.SmallUndercategoryFilteredColimits

/-! The right cone on the original marked slice projects to the same
cofinal restriction of the actual source cone. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

private abbrev C₀ (I : SSet.{u}) := LeanFormalizations.Quasicategories.simplicialJoin I (Δ[0] : SSet.{u})

private abbrev V {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) := simplicialUndercategory x

private abbrev A {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :=
  simplicialJoinAssociator (Δ[0] : SSet.{u}) (V x) (Δ[0] : SSet.{u})

private abbrev T {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :
    LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (V x) ⟶ I :=
  (simplicialUndercategoryHomEquiv x (V x) (𝟙 _)).val

private abbrev coneMark {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :=
  x ≫ simplicialRightConeDiagram.app I

private theorem markedRightCone_left {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :
    LeanFormalizations.Quasicategories.simplicialJoinInl _ (C₀ (V x)) ≫ (A x).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (T x ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      coneMark x := by
  let S := V x
  let P := (Δ[0] : SSet.{u})
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  have hA : LeanFormalizations.Quasicategories.simplicialJoinInl P (C₀ S) ≫ (A x).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl P S ≫
        LeanFormalizations.Quasicategories.simplicialJoinInl
          (LeanFormalizations.Quasicategories.simplicialJoin P S) P := by
    apply (cancel_mono (A x).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    rw [show LeanFormalizations.Quasicategories.simplicialJoinInl
        (LeanFormalizations.Quasicategories.simplicialJoin P S) P ≫ (A x).hom =
        Jn.map (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl S P) from
          simplicialJoinInl_comp_associator P S P, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  rw [← Category.assoc, hA, Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, ← Category.assoc]
  exact congrArg (· ≫ simplicialRightConeDiagram.app I)
    (simplicialUndercategoryHomEquiv x (V x) (𝟙 _)).property

private def markedRightCone {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :
    C₀ (V x) ⟶ simplicialUndercategory (coneMark x) :=
  (simplicialUndercategoryHomEquiv (coneMark x) _).symm
    ⟨(A x).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (T x ×ₘ 𝟙 _),
      markedRightCone_left x⟩

private theorem markedRightCone_projection {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :
    markedRightCone x ≫ simplicialUndercategoryProjection (coneMark x) =
      simplicialRightConeFunctor.map (simplicialUndercategoryProjection x) := by
  let P : SSet.{u} := Δ[0]
  let S := V x
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  rw [simplicialUndercategoryProjection_homEquiv, markedRightCone, Equiv.apply_symm_apply]
  change LeanFormalizations.Quasicategories.simplicialJoinInr P (C₀ S) ≫ (A x).inv ≫
    Jn.map (T x ×ₘ 𝟙 P) = Jn.map (simplicialUndercategoryProjection x ×ₘ 𝟙 P)
  have h := (Iso.eq_comp_inv (A x)).2 (simplicialJoinMapInr_comp_associator P S P)
  rw [← Category.assoc, ← h, ← Jn.map_comp, prod_comp, Category.id_comp]
  apply congrArg Jn.map
  apply Prod.ext
  · exact (simplicialUndercategoryProjection_homEquiv x (𝟙 _)).symm.trans (Category.id_comp _)
  · rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
  (v : a.obj.left ⟶ constantCoefficient K.obj)

private abbrev sourcePointedRightCone
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) :
    simplicialRightCone (coherentMarkedSlice a) ⟶ simplicialUndercategory onePointSpaceVertex :=
  markedRightCone (SSet.const (originalLiftedStage a)) ≫ pointedDiagram (actualSourceCoconeBasepoint K a v) l

theorem sourcePointedRightCone_projection (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) :
    sourcePointedRightCone K a v l ≫ pointedSpacesProjection =
      simplicialRightConeFunctor.map (simplicialUndercategoryProjection (SSet.const (originalLiftedStage a))) ≫
        HoyoisDegreeZero.sourceCone K := by
  rw [sourcePointedRightCone, Category.assoc, pointedDiagram_projection, ← Category.assoc]
  exact congrArg (· ≫ HoyoisDegreeZero.sourceCone K) (markedRightCone_projection (SSet.const (originalLiftedStage a)))

end
end HigherToposTheory.HoyoisEquivalenceRecognition

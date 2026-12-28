module

public import HigherToposTheory.Chapter4.RelativeNerveOverBaseNaturality
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter3.RelativeNerveFunctoriality
import all HigherToposTheory.Chapter4.RelativeNerveOverBaseNaturality
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits

/-! Ordinary reindexing preserves the strict relative nerve over the product
with its actual site. A chosen classifier over the original product restricts
along the same map. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}} {C D : Type u} [SmallCategory C] [SmallCategory D]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveOverReindex_projection (Q : D ⥤ C) (F : C ⥤ Over S) :
    relativeNerveReindex Q (F ⋙ Over.forget S) ≫ relativeNerveOverProjection F =
      relativeNerveOverProjection (Q ⋙ F) ≫ (S ◁ nerveMap Q) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [relativeNerveOverProjection, Category.assoc, whiskerLeft_fst, lift_fst, relativeNerveBaseMap]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨k⟩⟩ := n
    rw [NatTrans.comp_app_apply, relativeNerveCoconeMap_app]
    exact (relativeNerveCoconeMap_app (overStructureMap (Q ⋙ F)) x).symm
  · simp only [relativeNerveOverProjection, Category.assoc, whiskerLeft_snd, lift_snd]
    exact (isPullback_relativeNerveReindex Q (F ⋙ Over.forget S)).w

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing the actual strict diagram gives a strict relative-nerve pullback
over the product of the same site with the map of indexing nerves. -/
theorem isPullback_relativeNerveOverReindex (Q : D ⥤ C) (F : C ⥤ Over S) :
    IsPullback (relativeNerveReindex Q (F ⋙ Over.forget S))
      (relativeNerveOverProjection (Q ⋙ F)) (relativeNerveOverProjection F) (S ◁ nerveMap Q) := by
  refine IsPullback.of_bot ?_ (relativeNerveOverReindex_projection Q F)
    (isPullback_whiskerLeft_snd (A := S) (nerveMap Q))
  have h₁ : relativeNerveOverProjection (Q ⋙ F) ≫ snd S (nerve D) =
      relativeNerveProjection (Q ⋙ F ⋙ Over.forget S) := lift_snd _ _
  have h₂ : relativeNerveOverProjection F ≫ snd S (nerve C) =
      relativeNerveProjection (F ⋙ Over.forget S) := lift_snd _ _
  rw [h₁, h₂]
  exact isPullback_relativeNerveReindex Q (F ⋙ Over.forget S)

set_option backward.isDefEq.respectTransparency false in
/-- The relative nerve of an actual natural transformation has the original strict
reindexing comparison over the fixed site. -/
@[reassoc]
theorem relativeNerveOverReindex_naturality (Q : D ⥤ C) {F G : C ⥤ Over S}
    (η : F ⟶ G) :
    (relativeNerveOverMap (Functor.whiskerLeft Q η)).left ≫ relativeNerveReindex Q (G ⋙ Over.forget S) =
      relativeNerveReindex Q (F ⋙ Over.forget S) ≫ (relativeNerveOverMap η).left := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chosen whole classifier restricts along the literal map of indexing nerves.
The result classifies the actual relative nerve of the same restricted strict diagram. -/
theorem relativeNerveOverReindex_classifies
    {S : SSet.{u + 1}} {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    (Q : D ⥤ C) (F : C ⥤ Over S) (hF : leftFibrations (relativeNerveOverProjection F))
    (c : S ⊗ nerve C ⟶ spaces.{u})
    (hc : LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection F))
      (Over.mk (pullback.snd pointedSpacesProjection c))) :
    LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection (Q ⋙ F)))
      (Over.mk (pullback.snd pointedSpacesProjection ((S ◁ nerveMap Q) ≫ c))) := by
  let h := isPullback_relativeNerveOverReindex Q F
  let k := S ◁ nerveMap Q
  let e : Over.mk (relativeNerveOverProjection (Q ⋙ F)) ≅
      (Over.pullback k).obj (Over.mk (relativeNerveOverProjection F)) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  let e' : Over.mk (pullback.snd pointedSpacesProjection (k ≫ c)) ≅
      (Over.pullback k).obj (Over.mk (pullback.snd pointedSpacesProjection c)) :=
    (Over.pullbackComp k c).app (Over.mk pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso e (leftFibrations_pullbackObject _ _ hF))
    (Relation.EqvGen.trans _ _ _ (compactPullbackZigzag hc k)
      (LeftFibrationCovariantZigzag.of_iso e'.symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection)))

end
end HigherToposTheory

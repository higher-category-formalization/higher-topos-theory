module

public import HigherToposTheory.Chapter3.RelativeNerve
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Base change for the relative nerve

In [HTT Remark 3.2.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214),
precomposition of diagrams corresponds under the relative nerve to pullback
of simplicial sets over the indexing nerve.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory.RelativeNerve

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Reindexing commutes with applying a transformation to the diagram values. -/
@[reassoc]
theorem relativeNerveReindex_naturality (Q : D ⥤ C) {F G : C ⥤ SSet.{u}} (η : F ⟶ G) :
    relativeNerveMap (Functor.whiskerLeft Q η) ≫ relativeNerveReindex Q G =
      relativeNerveReindex Q F ≫ relativeNerveMap η := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The relative nerve of a reindexed diagram is the pullback of its relative
nerve along the induced map of indexing nerves, naturally in the diagram. -/
noncomputable def relativeNerveBaseChangeIso (Q : D ⥤ C) :
    (Functor.whiskeringLeft D C SSet.{u}).obj Q ⋙ relativeNerveFunctor ≅
      relativeNerveFunctor ⋙ Over.pullback (nerveMap Q) := by
  let h (F : C ⥤ SSet.{u}) := isPullback_relativeNerveReindex Q F
  refine NatIso.ofComponents (fun F ↦ Over.isoMk (h F).isoPullback (h F).isoPullback_hom_snd) ?_
  intro F G η
  let m : pullback (relativeNerveProjection F) (nerveMap Q) ⟶
      pullback (relativeNerveProjection G) (nerveMap Q) :=
    ((Over.pullback (nerveMap Q)).map (relativeNerveFunctor.map η)).left
  have hm_fst : m ≫ pullback.fst (relativeNerveProjection G) (nerveMap Q) =
      pullback.fst (relativeNerveProjection F) (nerveMap Q) ≫ relativeNerveMap η :=
    pullback.lift_fst _ _ _
  have hm_snd : m ≫ pullback.snd (relativeNerveProjection G) (nerveMap Q) =
      pullback.snd (relativeNerveProjection F) (nerveMap Q) :=
    pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  change relativeNerveMap (Functor.whiskerLeft Q η) ≫ (h G).isoPullback.hom =
    (h F).isoPullback.hom ≫ m
  apply pullback.hom_ext
  · simpa only [Category.assoc, hm_fst, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_fst_assoc] using relativeNerveReindex_naturality Q η
  · simp only [Category.assoc, hm_snd, IsPullback.isoPullback_hom_snd,
      relativeNerveMap_projection]

/-- The projection of the comparison to the original total space is the
relative nerve reindexing map. -/
@[reassoc (attr := simp)]
theorem relativeNerveBaseChangeIso_hom_fst (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    ((relativeNerveBaseChangeIso Q).hom.app F).left ≫
        pullback.fst (relativeNerveProjection F) (nerveMap Q) = relativeNerveReindex Q F :=
  (isPullback_relativeNerveReindex Q F).isoPullback_hom_fst

/-- The projection of the comparison to the new base is the projection of
the reindexed relative nerve. -/
@[reassoc (attr := simp)]
theorem relativeNerveBaseChangeIso_hom_snd (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    ((relativeNerveBaseChangeIso Q).hom.app F).left ≫
        pullback.snd (relativeNerveProjection F) (nerveMap Q) = relativeNerveProjection (Q ⋙ F) :=
  (isPullback_relativeNerveReindex Q F).isoPullback_hom_snd

end HigherToposTheory.RelativeNerve

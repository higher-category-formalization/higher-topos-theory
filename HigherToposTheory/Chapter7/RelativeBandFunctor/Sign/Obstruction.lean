module

public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.RelativeBandFunctor

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Group
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Bands
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Squares
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.LocalSystem
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.DiscreteSlice
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Compatibility
import all HigherToposTheory.Chapter1.NerveEdgeLocalization
import all HigherToposTheory.Chapter2.CartesianFibrations
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Foundations.GroupObjectDescent

/-!
# Failure of the second ordinary fibration in HTT 7.2.2.22

[HTT, April 2017, pp. 731–732](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=749)
asserts that both forgetful functors from fixed bands through bands to the
homotopy category of the base are Grothendieck fibrations.
This counterexample concerns the second functor under the Book convention.

Following [Yonoha’s sign argument](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3855#issuecomment-8173348581),
pull the sign local system back to the point. The same Cartesian square
gives the source group by transport. Vertical negation is distinct from the
identity but fixes the positive square in the homotopy category. This contradicts
uniqueness of factorization through an ordinary Cartesian lift. The first
projection and its use in the fixed-band pullback are unchanged.
-/

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (hX : IsInfinityTopos.{0,1} spaces.{0})
attribute [local instance] pointKan sourceKan pointSliceQuasi
set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of SignLocalSystem.pt)
local notation "SG" => (letI := discSliceCart hX P₀
                        letI := discSliceBraided hX P₀
                        CommGrpObj sourceDisc)

open CategoryTheory.Limits HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
local notation "T" => sliceAt spaces.{0} P₀
private theorem giveGroup :
    letI := sliceHomotopyCart hX P₀
    letI : BraidedCategory (T).HomotopyCategory := .ofCartesianMonoidalCategory
    ∀ (Y : (T).HomotopyCategory) [GrpObj Y] [IsCommMonObj Y]
      (f : HomotopyCategory.mk (overcategoryVertex (spacesEdge r)) ⟶ Y) [IsIso f],
      ∃ G : SG, @IsMonHom (T).HomotopyCategory _ _ _ _
        (@GrpObj.toMonObj (T).HomotopyCategory _ _ (HomotopyCategory.mk (overcategoryVertex (spacesEdge r)))
          (sourceBand hX G).sliceGrpObj) _ f := by
  let := sliceHomotopyCart hX P₀
  let : BraidedCategory (T).HomotopyCategory := .ofCartesianMonoidalCategory
  intro Y gY cY f hf
  let := discSliceCart hX P₀
  let := discSliceBraided hX P₀
  let I := discreteObjectsInclusion (T)
  let : PreservesFiniteProducts I := preservesFiniteProducts_discreteObjectsInclusion
    (isInfinityTopos_simplicialOvercategory hX P₀).connectivityAmbient.admitsFiniteColimits_op
  let : I.Monoidal := CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts _
  let ff : I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 (T))).ordinary.some
  let i : Y ≅ I.obj sourceDisc := (asIso f).symm
  let G := descendGroup I Y ff sourceDisc i
  refine ⟨G, ?_⟩
  let m : GrpObj (I.obj sourceDisc) := I.grpObjObj
  let e := Iso.refl (I.obj sourceDisc)
  have h₁ := isMonHom_grpObjOfIso e
  have h₂ := @isMonHom_inv_of_iso _ _ _ _ _ m.toMonObj (grpObjOfIso e).toMonObj e h₁
  have h₃ := descentHom I Y ff sourceDisc i
  have h₄ := @isMonHom_comp' _ _ _ _ _ _ (grpObjOfIso e).toMonObj m.toMonObj gY.toMonObj _ _ h₂ h₃
  change @IsMonHom _ _ _ _ _ (grpObjOfIso e).toMonObj gY.toMonObj (𝟙 _ ≫ f) at h₄
  rw [Category.id_comp] at h₄
  exact h₄
end
end SignObstruction

end

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor.PrismPath
private theorem eqAmbient {X : SSet.{1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{0,1} X) {a b : (discreteArrowCart X) _⦋0⦌}
    (v w : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (h : (SSet.mapHomotopyCategory (discreteArrowCartIncl X)).map v =
      (SSet.mapHomotopyCategory (discreteArrowCartIncl X)).map w) : v = w := by
  let := quasicategory_discreteArrowCart hX
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom v
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom w
  rw [← hf, ← hg, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk] at h
  rw [← hf, ← hg]
  have hp : IsCartesianFibration (arrowClassTarget (truncatedArrows X 2)) :=
    isCartesianFibration_truncatedArrowTarget 2 fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩
  have := hp.innerFibration
  let : (truncatedArrowFullSubcategory X 2 : SSet.{1}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (arrowClassTarget (truncatedArrows X 2))
  apply restrictCart hp f g
  let i := (truncatedArrowPullbackSubcategory X 2).ι
  exact restrictFull (fun x ↦ arrowVertexEquiv X (HomotopyCategory.objEquiv x) ∈
    truncatedArrows X 2) (f.map i) (g.map i) h
variable (hX : IsInfinityTopos.{0,1} spaces.{0})
attribute [local instance] pointKan sourceKan pointSliceQuasi
set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of SignLocalSystem.pt)
local notation "SG" => (letI := discSliceCart hX P₀
                        letI := discSliceBraided hX P₀
                        CommGrpObj sourceDisc)

theorem oneSquare (G : SG) :
    let a := sourceBand hX G
    ∃ (s : Edge a.arrowVertex a.arrowVertex) (t : Edge a.arrowVertex (signBand hX).arrowVertex),
      (s.map (discreteArrowCartIncl spaces.{0})).edge = vEdge.edge ∧
      (t.map (discreteArrowCartIncl spaces.{0})).edge = pEdge.edge ∧
      (IsGroupPullbackHom hX a (signBand hX) (homMk t) →
        ¬ (relativeBandToBase hX).IsPreFibered) := by
  intro a
  have ha : evaluateArrow.app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv SignSquares.D).symm Zdiagram) =
      (discreteArrowCartIncl spaces.{0}).app (op ⦋0⦌) a.arrowVertex := evaluateArrow_source
  obtain ⟨s, hs⟩ := liftCartesianSquare a a (vEdge.ofEq ha ha) vCartesian
  obtain ⟨t, ht, hw⟩ := liftPositive hX a rfl
  refine ⟨s, t, ?_, ht, fun h₂ ↦ ?_⟩
  · rw [hs]
    rfl
  · let w : a ⟶ signBand hX := ⟨homMk t, h₂⟩
    have hv : ambient.map (homMk s) ≫ (sourceIso hX G).hom = (sourceIso hX G).hom ≫ homMk vEdge := by
      unfold ambient
      rw [SSet.mapHomotopyCategory_map_homMk, hs, transportHom]
      change ((sourceIso hX G).hom ≫ homMk vEdge ≫ (sourceIso hX G).inv) ≫
        (sourceIso hX G).hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change ambient.map (homMk t) = (sourceIso hX G).hom ≫ homMk pEdge ≫ (targetIso hX).hom at hw
    have he : homMk s ≫ w.hom = w.hom := by
      apply eqAmbient hX
      change ambient.map (homMk s ≫ homMk t) = ambient.map (homMk t)
      rw [CategoryTheory.Functor.map_comp, hw, ← Category.assoc, hv,
        Category.assoc, ← Category.assoc (homMk vEdge), v_fixes_p]
    exact actual_sign_obstruction hX a (sourceIso hX G)
      ⟨homMk s, cancelGroup hX _ w w he⟩ w hv hw

end
end SignObstruction

end

section
open CategoryTheory SSet HigherToposTheory
open SignLocalSystem HigherToposTheory.RelativeBandFunctor SignSquares
open SSet.HomotopyCategory (homMk)

namespace SignObstruction

variable (hX : IsInfinityTopos.{0,1} spaces.{0})
attribute [local instance] pointKan sourceKan pointSliceQuasi
set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of SignLocalSystem.pt)
local notation "SG" hx:arg => (letI := discSliceCart hx P₀
                        letI := discSliceBraided hx P₀
                        CommGrpObj sourceDisc)

/-- Changing the group structure leaves the source vertex of the positive edge unchanged. -/
private theorem reusePositive
    (t : Edge (sourceBand hX (pointGroup hX)).arrowVertex (signBand hX).arrowVertex)
    (ht : (t.map (discreteArrowCartIncl spaces.{0})).edge = pEdge.edge)
    (G : SG hX) (hg : IsGroupPullbackHom hX (sourceBand hX G) (signBand hX) (homMk t)) :
    ¬ (relativeBandToBase hX).IsPreFibered := by
  obtain ⟨_, u, _, hu, obstruct⟩ := oneSquare hX G
  have e : u = t := Edge.ext (Subtype.ext (Subtype.ext (hu.trans ht.symm)))
  subst u
  exact obstruct hg

end SignObstruction

end

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
variable (hX : IsInfinityTopos.{0,1} spaces.{0})
attribute [local instance] pointKan sourceKan pointSliceQuasi
set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of SignLocalSystem.pt)
local notation "SG" => (letI := discSliceCart hX P₀
                        letI := discSliceBraided hX P₀
                        CommGrpObj sourceDisc)

open CategoryTheory.Limits HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
local notation "T" => sliceAt spaces.{0} P₀

/-- HTT 7.2.2.22 (2) for the positive sign square. The initial group only
selects the source vertex. Descending the pulled-back group changes neither
that vertex nor the representative of the square. -/
theorem positiveSourceGroup :
    let a := sourceBand hX (pointGroup hX)
    let b := signBand hX
    ∃ t : Edge a.arrowVertex b.arrowVertex,
      (t.map (discreteArrowCartIncl spaces.{0})).edge = pEdge.edge ∧
      ambient.map (homMk t) = (sourceIso hX (pointGroup hX)).hom ≫
        homMk pEdge ≫ (targetIso hX).hom ∧
      ∃ P : SlicePullback (SSet.const P₀) (SSet.const b.base)
          (SSet.yonedaEquiv.symm ((t.map (discreteArrowCartTarget spaces.{0})).ofEq
            a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge),
        let := sliceHomotopyCart hX P₀
        let : BraidedCategory (T).HomotopyCategory := .ofCartesianMonoidalCategory
        let := sliceHomotopyCart hX b.base
        let F := SSet.mapHomotopyCategory P.functor
        let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullbackFunctor hX P
        let : F.Monoidal := CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts _
        let := b.sliceGrpObj
        let : GrpObj (F.obj (HomotopyCategory.mk b.sliceVertex)) := F.grpObjObj
        IsCommMonObj (F.obj (HomotopyCategory.mk b.sliceVertex)) →
          ∃ G : SG, IsGroupPullbackHom hX (sourceBand hX G) b (homMk t) := by
  intro a b
  obtain ⟨t, ht, hw⟩ := liftPositive hX a rfl
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
    ((t.map (discreteArrowCartTarget spaces.{0})).ofEq
      a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex)
  refine ⟨t, ht, hw, P, ?_⟩
  intro cart braid cartB F prod mon grpB grp comm
  have iso := isIso_sliceMapOfEdge (a := a) (b := b) t P
  obtain ⟨G, hG⟩ := giveGroup hX (F.obj (HomotopyCategory.mk b.sliceVertex))
    (sliceMapOfEdge (a := a) (b := b) t P)
  exact ⟨G, t, rfl, P, hG⟩

end
end SignObstruction

end

section
open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open scoped Simplicial

namespace SignObstruction
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

section
variable {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}

private theorem sliceComm (b : RelativeBand hX) :
    letI := sliceHomotopyCart hX b.base
    letI : BraidedCategory (sliceAt X b.base).HomotopyCategory := .ofCartesianMonoidalCategory
    letI := b.sliceGrpObj
    IsCommMonObj (HomotopyCategory.mk b.sliceVertex) := by
  let := sliceHomotopyCart hX b.base
  let : BraidedCategory (sliceAt X b.base).HomotopyCategory := .ofCartesianMonoidalCategory
  let := discSliceCart hX b.base
  let := discSliceBraided hX b.base
  let : (sliceAt X b.base).Quasicategory := quasicategory_simplicialOvercategory _
  let I := discreteObjectsInclusion (sliceAt X b.base)
  let : PreservesFiniteProducts I := preservesFiniteProducts_discreteObjectsInclusion
    (isInfinityTopos_simplicialOvercategory hX b.base).connectivityAmbient.admitsFiniteColimits_op
  let : I.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : I.Braided := Functor.Braided.ofChosenFiniteProducts _
  let : GrpObj (I.obj b.group.X) := I.grpObjObj
  have : IsCommMonObj (I.obj b.group.X) := Functor.isCommMonObj_obj (F := I)
  have he : I.obj b.group.X = HomotopyCategory.mk b.sliceVertex := by
    rw [← HomotopyCategory.objEquiv.symm_apply_apply b.group.X]
    rfl
  let := b.sliceGrpObj
  have : IsMonHom (eqToIso he).hom := isMonHom_grpObjOfIso (eqToIso he)
  exact isCommMonObj_of_isMonHom (eqToIso he).hom
    (fun _ _ h ↦ (cancel_epi ((eqToIso he).hom ⊗ₘ (eqToIso he).hom)).mp h)

/-- Commutativity for the target monoid chosen in IsGroupPullbackHom. -/
private theorem pullbackComm {a b : RelativeBand hX} (s : Edge a.arrowVertex b.arrowVertex)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)) :
    letI := sliceHomotopyCart hX a.base
    letI := sliceHomotopyCart hX b.base
    letI : BraidedCategory (sliceAt X a.base).HomotopyCategory := .ofCartesianMonoidalCategory
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := b.sliceGrpObj
    letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
    IsCommMonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) := by
  let := sliceHomotopyCart hX a.base
  let := sliceHomotopyCart hX b.base
  let : BraidedCategory (sliceAt X a.base).HomotopyCategory := .ofCartesianMonoidalCategory
  let : BraidedCategory (sliceAt X b.base).HomotopyCategory := .ofCartesianMonoidalCategory
  let F := SSet.mapHomotopyCategory P.functor
  let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullbackFunctor hX P
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : F.Braided := Functor.Braided.ofChosenFiniteProducts _
  let := b.sliceGrpObj
  have : IsCommMonObj (HomotopyCategory.mk b.sliceVertex) := sliceComm b
  exact Functor.isCommMonObj_obj (F := F) (M := HomotopyCategory.mk b.sliceVertex)

end

end
end SignObstruction

end

section
open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.RelativeBandFunctor

open SignObstruction
namespace HigherToposTheory.RelativeBandFunctor

/-- Under the homotopy-category convention in the Book, the second projection
following HTT Notation 7.2.2.22 fails even the ordinary prefibration condition. -/
public theorem not_isPreFibered_relativeBandToBase_spaces :
    ¬ (relativeBandToBase isInfinityTopos_spaces.{0}).IsPreFibered := by
  let hX := isInfinityTopos_spaces.{0}
  obtain ⟨t, ht, _, P, chooseGroup⟩ := positiveSourceGroup hX
  obtain ⟨G, hG⟩ := chooseGroup (pullbackComm
    (a := sourceBand hX (pointGroup hX)) (b := signBand hX) t P)
  exact reusePositive hX t ht G hG

end HigherToposTheory.RelativeBandFunctor

end

module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereTestCover
import HigherToposTheory.Chapter5.AdjunctionUnitInitial
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeActionComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeSphereCoordinates
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereCoordinates
import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.SpacesArrowShapeModel
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent.TowerCounit
import HigherToposTheory.Chapter2.BifibrationTerminalFactors

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
theorem unitLift {C : SSet.{u+1}} [C.Quasicategory] (L : spaces.{u} ⟶ C) (F : C ⟶ spaces.{u})
    (h : IsQuasicategoryLeftAdjoint L F) (a : C _⦋0⦌)
    (i : HomotopyCategory.mk (L.app (op ⦋0⦌) pointSpace) ≅ HomotopyCategory.mk a) :
    ∃ v : (fixedSourceComma pointSpace F) _⦋0⦌,
      (fixedSourceCommaProjection pointSpace F).app (op ⦋0⦌) v = a ∧
        IsInitial (fixedSourceComma pointSpace F) v := by
  let p := fixedSourceCommaProjection pointSpace F
  have hp : IsLeftFibration p := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (leftFibrations_fixedSourceArrowsTarget _))
  let : InnerFibration p := ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hp _ i hi⟩
  let : (fixedSourceComma pointSpace F).Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨η,h₀,h₁,hu⟩ := h.exists_unit_isInitial
  have H : ∃ v : (fixedSourceComma pointSpace F) _⦋0⦌,
      p.app (op ⦋0⦌) v = L.app (op ⦋0⦌) pointSpace ∧ IsInitial (fixedSourceComma pointSpace F) v := by
    have aux (c : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}) :
        ∃ v : (fixedSourceComma (SSet.yonedaEquiv c) F) _⦋0⦌,
          (fixedSourceCommaProjection (SSet.yonedaEquiv c) F).app (op ⦋0⦌) v =
            L.app (op ⦋0⦌) (SSet.yonedaEquiv c) ∧
          IsInitial (fixedSourceComma (SSet.yonedaEquiv c) F) v := by
      refine ⟨_,?_,hu c⟩
      rw [← SSet.yonedaEquiv_comp,fixedSourceCommaLift_projection,SSet.yonedaEquiv_comp]
    have hh := aux (SSet.yonedaEquiv.symm pointSpace)
    rwa [Equiv.apply_symm_apply] at hh
  obtain ⟨v,hv,hinit⟩ := H
  obtain ⟨w,hw,⟨e⟩⟩ := ClosedExhaustionSheafDescent.exists_isIso_lift_of_categoricalFibrations p
    (categoricalFibrations_of_isLeftFibration hp) v a (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫ i)
  refine ⟨w,hw,?_⟩
  rw [← SimplicialMap.isHInitial_iff_isInitial] at hinit ⊢
  exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1 hinit
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
theorem unitEdgeLift {C : SSet.{u+1}} [C.Quasicategory] (L : spaces.{u} ⟶ C) (F : C ⟶ spaces.{u})
    (h : IsQuasicategoryLeftAdjoint L F) {a x : C _⦋0⦌}
    (i : HomotopyCategory.mk (L.app (op ⦋0⦌) pointSpace) ≅ HomotopyCategory.mk a)
    (A : Edge a x) :
    ∃ (v w : (fixedSourceComma pointSpace F) _⦋0⦌) (m : Edge v w),
      (m.map (fixedSourceCommaProjection pointSpace F)).edge = A.edge ∧
      IsInitial (fixedSourceComma pointSpace F) v ∧
      IsInitial (simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u+1}) ⟶ _))
        (overcategoryVertex m) := by
  let p := fixedSourceCommaProjection pointSpace F
  have hp : leftFibrations p := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (leftFibrations_fixedSourceArrowsTarget _)
  obtain ⟨v,hv,hi⟩ := unitLift L F h a i
  have hδ : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u+1}) ⟶ Δ[1]) := by
    rw [stdSimplex.δ_one_eq_const]
    exact leftAnodyneExtensions_initialVertex_stdSimplex 1
  let : HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) p := hδ _ hp
  let sq : CommSq (SSet.const v) (stdSimplex.δ (1 : Fin 2)) p (SSet.yonedaEquiv.symm A.edge) :=
    ⟨by rw [SSet.const_comp,A.δ_one_yonedaEquiv_symm,SSet.yonedaEquiv_symm_zero]; exact congrArg _ hv⟩
  let w := (fixedSourceComma pointSpace F).δ 0 (SSet.yonedaEquiv sq.lift)
  let m : Edge v w := ⟨SSet.yonedaEquiv sq.lift,by
    change (fixedSourceComma pointSpace F).δ 1 _ = v
    rw [← stdSimplex.yonedaEquiv_δ_comp,sq.fac_left,SSet.yonedaEquiv_const],rfl⟩
  refine ⟨v,w,m,?_,hi,?_⟩
  · change p.app (op ⦋1⦌) (SSet.yonedaEquiv sq.lift) = _
    rw [← SSet.yonedaEquiv_comp,sq.fac_right,Equiv.apply_symm_apply]
  · apply isInitial_simplicialOvercategory_of_isInitial_projection
    rwa [simplicialOvercategoryProjection_overcategoryVertex]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
variable {E S K T : SSet.{u}} {p : E ⟶ S} {q : K ⟶ S}
def secPoint (f : K ⟶ E) (h : f ≫ p = q) : (Δ[0] : SSet.{u}) ⟶ sectionSpace p q :=
  (sectionSpaceHomEquiv p q _).symm ⟨fst _ _ ≫ f, by rw [Category.assoc,h]⟩
def readSec (s : (Δ[0] : SSet.{u}) ⟶ sectionSpace p q) : K ⟶ E :=
  lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (sectionSpaceHomEquiv p q _ s).val
theorem readSec_over (s : (Δ[0] : SSet.{u}) ⟶ sectionSpace p q) : readSec s ≫ p = q := by
  rw [readSec,Category.assoc,(sectionSpaceHomEquiv p q _ s).property,lift_fst_assoc,Category.id_comp]
theorem readSec_point (f : K ⟶ E) (h : f ≫ p = q) : readSec (secPoint f h) = f := by
  simp only [readSec,secPoint,Equiv.apply_symm_apply,lift_fst_assoc,Category.id_comp]
theorem point_readSec (s : (Δ[0] : SSet.{u}) ⟶ sectionSpace p q) :
    secPoint (readSec s) (readSec_over s) = s := by
  apply (sectionSpaceHomEquiv p q _).injective
  apply Subtype.ext
  rw [secPoint,Equiv.apply_symm_apply]
  have he : fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change fst _ _ ≫ readSec s = _
  rw [readSec,← Category.assoc,he,Category.id_comp]
theorem secPoint_res {q' : T ⟶ S} (j : T ⟶ K) (hj : j ≫ q = q') (f : K ⟶ E) (h : f ≫ p = q) :
    secPoint f h ≫ sectionSpaceRestrictTo p j hj =
      secPoint (j ≫ f) (by rw [Category.assoc,h,hj] : (j ≫ f) ≫ p = q') := by
  apply (sectionSpaceHomEquiv p q' _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_restrictTo,secPoint,secPoint,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp
theorem readSec_res {q' : T ⟶ S} (j : T ⟶ K) (hj : j ≫ q = q')
    (s : (Δ[0] : SSet.{u}) ⟶ sectionSpace p q) :
    readSec (s ≫ sectionSpaceRestrictTo p j hj) = j ≫ readSec s := by
  conv => lhs; rw [← point_readSec s,secPoint_res,readSec_point]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
variable {x : spaces.{u} _⦋0⦌}
    {A B : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌}
    {s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x}
abbrev readFiber (z : (pointSliceFiber A s) _⦋0⦌) :=
  readSec (SSet.yonedaEquiv.symm z ≫ pullback.fst (pointSliceFiberOver A).hom s)
theorem readFiber_end (z : (pointSliceFiber A s) _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ readFiber z = readSec s := by
  have he : SSet.yonedaEquiv.symm z ≫ pullback.fst (pointSliceFiberOver A).hom s ≫
      (pointSliceFiberOver A).hom = s := by
    rw [pullback.condition,← Category.assoc,
      show SSet.yonedaEquiv.symm z ≫ pullback.snd (pointSliceFiberOver A).hom s = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _,Category.id_comp]
  unfold readFiber
  rw [← readSec_res (stdSimplex.δ (0 : Fin 2))
    (show _ ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct x A).edge = SSet.const x from
      (overVertexEdgeStruct x A).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x))]
  exact congrArg readSec ((Category.assoc _ _ _).trans he)
theorem makeFiberPoint (f : (Δ[1] : SSet.{u+1}) ⟶ spacesPointed.{u})
    (hf : f ≫ spacesProj = SSet.yonedaEquiv.symm (overVertexEdgeStruct x A).edge)
    (he : stdSimplex.δ (0 : Fin 2) ≫ f = readSec s) :
    ∃ z : (pointSliceFiber A s) _⦋0⦌, readFiber z = f := by
  have hc : secPoint f hf ≫ (pointSliceFiberOver A).hom = 𝟙 _ ≫ s := by
    rw [Category.id_comp]
    apply (show Function.Injective (readSec (p := spacesProj.{u}) (q := (SSet.const x :
      (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}))) from by
        intro a b hab
        rw [← point_readSec a,← point_readSec b]
        congr 1)
    unfold pointSliceFiberOver
    dsimp only [Over.mk_hom]
    rw [readSec_res,readSec_point,he]
  refine ⟨SSet.yonedaEquiv (pullback.lift (secPoint f hf) (𝟙 _) hc),?_⟩
  unfold readFiber
  rw [Equiv.symm_apply_apply,pullback.lift_fst,readSec_point]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
variable {x : spaces.{u} _⦋0⦌}
    {A B : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌}
    {s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x}
open scoped SSet.modelCategoryQuillen
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
theorem actTriangle (l : Edge A B) (z : π₀ (pointSliceFiber A s)) :
    ∃ (a : (pointSliceFiber A s) _⦋0⦌) (b : (pointSliceFiber B s) _⦋0⦌)
      (t : (Δ[2] : SSet.{u+1}) ⟶ spacesPointed.{u}),
      π₀.mk a = z ∧ π₀.mk b = fiberπ₀Map l s z ∧
      t ≫ spacesProj = edgeSimplexInSpaces l ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = readFiber a ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = readFiber b := by
  let : WeakEquivalence (kanFiberMap (edgeSectionSrcMap l) s) :=
    weakEquivalence_kanFiberMap_edgeSectionSrcMap l s
  obtain ⟨c,rfl⟩ := (bijective_mapπ₀_of_weakEquivalence (kanFiberMap (edgeSectionSrcMap l) s)).2 z
  obtain ⟨v,rfl⟩ := π₀.mk_surjective c
  let φ := SSet.yonedaEquiv.symm v ≫ pullback.fst (edgeSectionOver l).hom s
  refine ⟨(kanFiberMap (edgeSectionSrcMap l) s).app (op ⦋0⦌) v,
    (kanFiberMap (edgeSectionTgtMap l) s).app (op ⦋0⦌) v,
    readSec φ,rfl,(fiberπ₀Map_apply l s (π₀.mk v)).symm,readSec_over φ,?_,?_⟩
  · unfold readFiber
    rw [← SSet.yonedaEquiv_symm_comp,Category.assoc,
      show kanFiberMap (edgeSectionSrcMap l) s ≫ pullback.fst (pointSliceFiberOver A).hom s =
        pullback.fst (edgeSectionOver l).hom s ≫ (edgeSectionSrcMap l).left from pullback.lift_fst _ _ _,
      ← Category.assoc]
    exact (readSec_res _ (δ_one_edgeSimplexInSpaces l) φ).symm
  · unfold readFiber
    rw [← SSet.yonedaEquiv_symm_comp,Category.assoc,
      show kanFiberMap (edgeSectionTgtMap l) s ≫ pullback.fst (pointSliceFiberOver B).hom s =
        pullback.fst (edgeSectionOver l).hom s ≫ (edgeSectionTgtMap l).left from pullback.lift_fst _ _ _,
      ← Category.assoc]
    exact (readSec_res _ (δ_zero_edgeSimplexInSpaces l) φ).symm
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
variable {x : spaces.{u} _⦋0⦌}
    {A B : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌}
    {s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x}
private theorem secEnd {E S K : SSet.{u}} (p : E ⟶ S) (q : K ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ sectionSpace p q) (i : Fin 2) :
    readSec (stdSimplex.δ i ≫ f) = lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ i) ≫
      (sectionSpaceHomEquiv p q _ f).val := by
  rw [readSec,sectionSpaceHomEquiv_comp_parameter,← Category.assoc,lift_whiskerLeft]
-- Compare both endpoints of a path after evaluating the section-space pullback.
set_option maxHeartbeats 320000 in
theorem readPath (v w : (pointSliceFiber A s) _⦋0⦌) (h : π₀.mk v = π₀.mk w) :
    ∃ t : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ spacesPointed.{u},
      t ≫ spacesProj = fst _ _ ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct x A).edge ∧
      SSet.ι₀ ≫ t = readFiber v ∧ SSet.ι₁ ≫ t = readFiber w ∧
      (stdSimplex.δ (0 : Fin 2) ▷ Δ[1]) ≫ t = fst _ _ ≫ readSec s := by
  obtain ⟨e⟩ := ClosedExhaustionSheafDescent.exists_edge_of_π₀_eq h
  let f := SSet.yonedaEquiv.symm e.edge ≫ pullback.fst (pointSliceFiberOver A).hom s
  let q := SSet.yonedaEquiv.symm (overVertexEdgeStruct x A).edge
  refine ⟨(sectionSpaceHomEquiv spacesProj q _ f).val,(sectionSpaceHomEquiv spacesProj q _ f).property,?_,?_,?_⟩
  · unfold readFiber
    rw [← e.δ_one_yonedaEquiv_symm,Category.assoc,secEnd, stdSimplex.δ_one_eq_const,SSet.comp_const]
    rfl
  · unfold readFiber
    rw [← e.δ_zero_yonedaEquiv_symm,Category.assoc,secEnd, stdSimplex.δ_zero_eq_const,SSet.comp_const]
    rfl
  · have hc : f ≫ (pointSliceFiberOver A).hom = stdSimplex.isTerminalObj₀.from _ ≫ s := by
      unfold f
      rw [Category.assoc,pullback.condition,← Category.assoc]
      exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have he : stdSimplex.δ (0 : Fin 2) ≫ q = (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ _) := by
      unfold q
      rw [(overVertexEdgeStruct x A).δ_zero_yonedaEquiv_symm,SSet.yonedaEquiv_symm_zero]
    rw [← sectionSpaceHomEquiv_comp_restrictTo spacesProj _ he f]
    change (sectionSpaceHomEquiv _ _ _ (f ≫ (pointSliceFiberOver A).hom)).val = _
    rw [hc,sectionSpaceHomEquiv_comp_parameter,readSec,← Category.assoc]
    congr 1
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
-- Check each of the three horn faces and the two boundary identities of the lift.
set_option maxHeartbeats 350000 in
theorem lastFill {E S : SSet.{u}} {p : E ⟶ S} (hp : IsLeftFibration p)
    (a b c : (Δ[2] : SSet.{u}) ⟶ E) (g : (Δ[3] : SSet.{u}) ⟶ S)
    (hab : stdSimplex.δ (0 : Fin 3) ≫ a = stdSimplex.δ (0 : Fin 3) ≫ b)
    (hac : stdSimplex.δ (1 : Fin 3) ≫ a = stdSimplex.δ (0 : Fin 3) ≫ c)
    (hbc : stdSimplex.δ (1 : Fin 3) ≫ b = stdSimplex.δ (1 : Fin 3) ≫ c)
    (ha : a ≫ p = stdSimplex.δ (0 : Fin 4) ≫ g)
    (hb : b ≫ p = stdSimplex.δ (1 : Fin 4) ≫ g)
    (hc : c ≫ p = stdSimplex.δ (2 : Fin 4) ≫ g)
    (hg : IsDegenerateEdge (stdSimplexFinalEdge 2 ≫ g)) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ E, t ≫ p = stdSimplex.δ (3 : Fin 4) ≫ g ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = stdSimplex.δ (2 : Fin 3) ≫ b ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = stdSimplex.δ (2 : Fin 3) ≫ a := by
  let f : ∀ j : Fin 4, j ≠ Fin.last 3 → ((Δ[2] : SSet.{u}) ⟶ E) :=
    fun j _ => if j = 0 then a else if j = 1 then b else c
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first
      | exact (hj rfl).elim
      | exact (hk rfl).elim
      | exact (absurd hjk (by decide))
      | exact hab
      | exact hac
      | exact hbc
  have sq : CommSq hf.desc (horn 3 (Fin.last 3)).ι p g := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc,hf.ι_desc,← Category.assoc,horn.ι_ι]
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact (hj rfl).elim⟩
  let : sq.HasLift := hasLift_lastHorn_of_isLeftFibration_of_degenerateFinalEdge hp sq hg
  have hface (j : Fin 4) (hj : j ≠ Fin.last 3) : stdSimplex.δ j ≫ sq.lift = f j hj := by
    rw [← horn.ι_ι _ _ hj,Category.assoc,sq.fac_left,hf.ι_desc]
  refine ⟨stdSimplex.δ (3 : Fin 4) ≫ sq.lift,by rw [Category.assoc,sq.fac_right],?_,?_⟩
  · rw [← Category.assoc,show stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) by decide,
        Category.assoc,hface 1 (by decide)]
    rfl
  · rw [← Category.assoc,show stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) by decide,
        Category.assoc,hface 0 (by decide)]
    rfl
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
set_option maxHeartbeats 500000 in
theorem pathTriangle {E S : SSet.{u}} {p : E ⟶ S} (hp : IsLeftFibration p)
    (t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E) (q : (Δ[1] : SSet.{u}) ⟶ S)
    (w : (Δ[0] : SSet.{u}) ⟶ E) (ht : t ≫ p = fst _ _ ≫ q)
    (hw : (stdSimplex.δ (0 : Fin 2) ▷ Δ[1]) ≫ t = fst _ _ ≫ w) :
    ∃ r : (Δ[2] : SSet.{u}) ⟶ E, r ≫ p = stdSimplex.σ 0 ≫ q ∧
      stdSimplex.δ (1 : Fin 3) ≫ r = SSet.ι₀ ≫ t ∧
      stdSimplex.δ (0 : Fin 3) ≫ r = SSet.ι₁ ≫ t := by
  let u₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 0
  let u₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 1
  let g : (Δ[3] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 0 ≫ u₁
  let a := u₁ ≫ SSet.ι₁ ≫ t
  let b := lift u₁ u₀ ≫ t
  let c := lift u₀ u₁ ≫ t
  have hside (j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (hj : j ≫ fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
      j ≫ t = stdSimplex.isTerminalObj₀.from _ ≫ w := by
    have he : j = lift (stdSimplex.isTerminalObj₀.from _) (j ≫ snd _ _) ≫
        (stdSimplex.δ (0 : Fin 2) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc,whiskerRight_fst,lift_fst_assoc,stdSimplex.δ_zero_eq_const,SSet.comp_const,hj]
      · rw [Category.assoc,whiskerRight_snd,lift_snd]
    rw [he,Category.assoc,hw,lift_fst_assoc]
  have hab : stdSimplex.δ (0 : Fin 3) ≫ a = stdSimplex.δ (0 : Fin 3) ≫ b := by
    unfold a b
    simp only [← Category.assoc]
    apply Eq.trans (hside _ ?_) (hside _ ?_).symm <;>
      (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hac : stdSimplex.δ (1 : Fin 3) ≫ a = stdSimplex.δ (0 : Fin 3) ≫ c := by
    unfold a c
    simp only [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hbc : stdSimplex.δ (1 : Fin 3) ≫ b = stdSimplex.δ (1 : Fin 3) ≫ c := by
    unfold b c
    rw [← Category.assoc,← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)
  obtain ⟨r,hr,h₁,h₀⟩ := lastFill hp a b c (g ≫ q) hab hac hbc
    (by unfold a; rw [Category.assoc,Category.assoc,ht,SSet.ι₁_fst_assoc,← Category.assoc]; congr 1)
    (by unfold b; rw [Category.assoc,ht,lift_fst_assoc,← Category.assoc]; congr 1; decide)
    (by unfold c; rw [Category.assoc,ht,lift_fst_assoc,← Category.assoc]; congr 1; decide)
    (by
      refine ⟨q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),?_⟩
      rw [← Category.assoc,show stdSimplexFinalEdge 2 ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 1) from by
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl,SSet.const_comp])
  refine ⟨r,hr.trans ?_,h₁.trans ?_,h₀.trans ?_⟩
  · rw [← Category.assoc]; congr 1; decide
  · unfold b
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)
  · unfold a
    rw [← Category.assoc,show stdSimplex.δ (2 : Fin 3) ≫ u₁ = 𝟙 _ by decide,Category.id_comp]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
variable {x : spaces.{u} _⦋0⦌}
    {A B : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌}
    {s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x}
open scoped CategoryTheory.Prod
theorem edgeIdSimplex (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌) :
    edgeSimplexInSpaces (Edge.id W) =
      stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct x W).edge := by
  have hId : SSet.yonedaEquiv.symm (Edge.id W).edge =
      stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm W := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,Edge.id_edge,stdSimplex.yonedaEquiv_σ_comp,Equiv.apply_symm_apply]
  have hV := simplicialOvercategoryVertexEquiv_overcategoryVertex (overVertexEdgeStruct x W)
  rw [overcategoryVertex_overVertexEdgeStruct] at hV
  rw [edgeSimplexInSpaces,hId,simplicialOvercategoryHomEquiv_naturality,
    ← simplicialOvercategoryVertexEquiv_apply_val,hV,← Category.assoc,← Category.assoc]
  congr 1
  rw [Category.assoc,Iso.inv_comp_eq]
  have hN := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u+1}
    (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)
  rw [show SSet.stdSimplex.{u+1}.map (𝟙 ⦋0⦌) = 𝟙 _ from SSet.stdSimplex.map_id ⦋0⦌] at hN
  refine hN.trans ?_
  congr 1
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

theorem sameTriangle (v w : (pointSliceFiber A s) _⦋0⦌) (h : π₀.mk v = π₀.mk w) :
    ∃ t : (Δ[2] : SSet.{u+1}) ⟶ spacesPointed.{u},
      t ≫ spacesProj = edgeSimplexInSpaces (Edge.id A) ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = readFiber v ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = readFiber w := by
  obtain ⟨t,ht,h₀,h₁,hw⟩ := readPath v w h
  obtain ⟨r,hr,hr₁,hr₀⟩ := pathTriangle ((isLeftFibration_iff_leftFibrations _).2
    (leftFibrations_fixedSourceArrowsTarget _)) t _ _ ht hw
  exact ⟨r,hr.trans (edgeIdSimplex A).symm,hr₁.trans h₀,hr₀.trans h₁⟩
end
end HigherToposTheory.RelativeHomotopySequence
end

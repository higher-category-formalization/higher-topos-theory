module

public import HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalStageFibrations
public import HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalLimits
public import HigherToposTheory.Chapter3.MarkedSharpSequentialFatApex
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinementExistence
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpSequentialSliceComparison
import all HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalStageFibrations
import all HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalLimits
import all HigherToposTheory.Chapter3.MarkedSharpSequentialFatApex
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedSharpOriginalApexNaturality
import all HigherToposTheory.Chapter3.MarkedSharpOriginalSliceSource
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits

public import HigherToposTheory.Chapter3.MarkedSharpSequentialApexTriangles
import all HigherToposTheory.Chapter3.MarkedSharpSequentialApexTriangles

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {S : SSet.{u}} (K : ℕ ⥤ Over S)
  (ι : K ⟶ (Functor.const ℕ).obj (Over.mk (𝟙 S)))
  (F G : AmbientDg S) [ModelCategory MarkedSSet.{u}] [ModelCategory (AmbientDg S)]

/-- Sharp fully faithful descent on a sequence of monomorphic
attachments. All comparison maps are those of the original marked
adjunction and the original colimit of its bases. -/
private theorem geometricWeakEquivalence_originalSharpEnd_of_sequentialAttachment
    (hc : IsColimit (Cocone.mk (Over.mk (𝟙 S)) ι))
    (hMono : ∀ n, Mono (sharpStageStep K n).left)
    [IsFibrant F] [IsCofibrant F] [IsFibrant G]
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hPC : cofibrations (AmbientDg S) = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences (AmbientDg S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations (AmbientDg S) = projectiveFibrations (coherentRealization.obj S))
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom)
    (M₀ : ∀ n, MarkedOriginalSharpModels (sharpStageBase K n))
    (hEq : ∀ n, (M₀ n).Criterion) :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) := by
  let (n : ℕ) : ModelCategory (StageDg K n) := (M₀ n).projective
  let R := chooseSequentialMarkedSharpRefinement K F G hMW hMF hPF
    (fun n ↦ (M₀ n).projective_cofibrations) (fun n ↦ (M₀ n).projective_weak)
    (fun n ↦ (M₀ n).projective_fibrations)
  let c₀ := Cocone.mk (Over.mk (𝟙 S)) ι
  let A := sequentialOriginalSharpTower K F G
  let B := sequentialOriginalSliceTower K F G
  let C := (restrictedRealizedLabelSharp F G).mapCone c₀.op
  let D := (sharpSourceHom (unstraightenedGlobal F) (unstraightenedGlobal G)).mapCone c₀.op
  let LC : IsLimit C := isLimit_sequentialOriginalSharpTower K F G hc
  let LD : IsLimit D := isLimit_sequentialOriginalSliceTower K F G hc
  let ea := LC.conePointUniqueUpToIso (limit.isLimit A)
  let eb := LD.conePointUniqueUpToIso (limit.isLimit B)
  let a := sequentialOriginalSharpRoof K F G R
  let c := sequentialRefinedSharpComparison K F G R
  let b := sequentialOriginalSliceRoof K F G R
  let x := limit.lift _ (sequentialRefinedSharpApexCone K F G R)
  let e₀ := sequentialFatConeApex K ι F G
  let r₀ := originalSliceTopSourceComparison F G
  let v := coherentMarkedUnstraighteningOriginalSharpEnd F G
  let e := e₀ ≫ ea.hom
  let v' := v ≫ r₀.hom ≫ eb.hom
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have Hw {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] : W f :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (hasSimplicialHomotopyInverse_of_isIso f)
  have he : W e := W.comp_mem _ _ (originalFatApexMap_geometric F G _ _ hMW hPC hPW hPF) (Hw ea.hom)
  have ha (n : ℕ) := markedLocalStage_geometric (sharpStageLabel K n) (M₀ n) (hEq n) F G hMF hPF hG
    (R.stage n)
  have heπ (n : ℕᵒᵖ) : ea.hom ≫ limit.π A n = C.π.app n :=
    IsLimit.conePointUniqueUpToIso_hom_comp LC (limit.isLimit A) n
  have hbπ (n : ℕᵒᵖ) : eb.hom ≫ limit.π B n = D.π.app n :=
    IsLimit.conePointUniqueUpToIso_hom_comp LD (limit.isLimit B) n
  have hl : x ≫ limMap a = e := by
    apply limit.hom_ext
    intro n
    calc
      (x ≫ limMap a) ≫ limit.π A n =
          (sequentialRefinedSharpApexCone K F G R).π.app n ≫ a.app n := by
        rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
      _ = e₀ ≫ C.π.app n := (sequentialFatApexTriangle K ι F G R n).symm
      _ = (e₀ ≫ ea.hom) ≫ limit.π A n :=
        (congrArg (e₀ ≫ ·) (heπ n).symm).trans (Category.assoc _ _ _).symm
  have hr : x ≫ limMap c = v' ≫ limMap b := by
    apply limit.hom_ext
    intro n
    let U := sequentialRefinedSliceTower K F G R
    let k := sequentialRefinedSharpApexLeg K F G R n.unop
    let d := originalDirectSliceRestriction (sharpStageLabel K n.unop) F G
    let u := sharpMapOverPrecomp ((markedUn (S := sharpStageBase K n.unop)).map (R.stage n.unop).projection)
      (unstraightenedLocal (sharpStageLabel K n.unop) G)
    have h : r₀.hom ≫ D.π.app n ≫ b.app n = d ≫ u := sequentialSliceApexTriangle K ι F G R n.unop
    calc
      (x ≫ limMap c) ≫ limit.π U n = k ≫ c.app n := by
        rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
        rfl
      _ = v ≫ d ≫ u := sequentialRefinedSharpApexLeg_comparison K F G R n.unop
      _ = v ≫ r₀.hom ≫ D.π.app n ≫ b.app n := congrArg (v ≫ ·) h.symm
      _ = v ≫ r₀.hom ≫ (eb.hom ≫ limit.π B n) ≫ b.app n := by rw [hbπ]
      _ = v' ≫ (limit.π B n ≫ b.app n) := by
        change v ≫ r₀.hom ≫ (eb.hom ≫ limit.π B n) ≫ b.app n =
          (v ≫ r₀.hom ≫ eb.hom) ≫ (limit.π B n ≫ b.app n)
        simp only [Category.assoc]
      _ = v' ≫ (limMap b ≫ limit.π U n) := congrArg (v' ≫ ·) (limMap_π b n).symm
      _ = _ := (Category.assoc _ _ _).symm
  have hv := geometricWeakEquivalence_of_sequentialLimitRoof a c b
    (kanComplex_sequentialOriginalSharpTower K F G hPC hPF 0)
    (kanComplex_sequentialOriginalSliceTower K F G hG 0)
    (fun n ↦ fibration_sequentialOriginalSharpTower K F G hPF n (hMono n))
    (fun n ↦ fibration_sequentialOriginalSliceTower K F G hG n (hMono n))
    (fun n ↦ (ha n).1) (fun n ↦ (ha n).2.1)
    (fun n ↦ W.comp_mem _ _ (Hw (originalSliceSourceComparison (sharpStageLabel K n) F G).hom) (ha n).2.2)
    x e v' he hl hr
  exact W.of_postcomp _ _ (W.comp_mem _ _ (Hw r₀.hom) (Hw eb.hom)) hv

end
end HigherToposTheory

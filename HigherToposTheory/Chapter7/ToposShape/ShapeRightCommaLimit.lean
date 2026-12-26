module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne

/-!
# Comparing a shape right comma with a limit of slice topoi

For HTT Remark 7.1.6.15, a comparison of the cone categories over one entire
presentation transfers finality to the literal right comma over its pro-space.
Its final vertex projects to the apex of the chosen limit of slice topoi.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory.ToposShape

private theorem limitVertex_projection {C K : SSet.{v}}
    (c : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ C) :
    (simplicialOvercategoryProjection (simplicialJoinInr Δ[0] K ≫ c)).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv _).symm ⟨c, rfl⟩) =
      SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ c) := by
  let z := (simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ c)).symm ⟨c, rfl⟩
  change (simplicialOvercategoryProjection _).app (op ⦋0⦌) z = _
  calc
    _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ simplicialOvercategoryProjection _) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    _ = _ := by
      rw [simplicialOvercategoryProjection_homEquiv,
        ← simplicialOvercategoryVertexEquiv_apply_val]
      simp [z]

private theorem final_iff_of_categoryEquivalence {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f)
    (x : X _⦋0⦌) : IsFinal X x ↔ IsFinal Y (f.app (op ⦋0⦌) x) := by
  rw [← SimplicialMap.isHFinal_iff_isFinal x,
    ← SimplicialMap.isHFinal_iff_isFinal (f.app (op ⦋0⦌) x)]
  exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf) x).symm

/-- A comparison over `C` of the cone categories of two diagrams transports
the original limiting cone to a final vertex of the right comma over the
target limit. The final vertex projects to the specified source limit. -/
theorem exists_final_rightComma_of_limitConeComparison
    {C D K : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (c : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ C)
    (d : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ D)
    (hc : IsLimitDiagram c) (hd : IsLimitDiagram d)
    (e : Over.mk (simplicialOvercategoryProjection (simplicialJoinInr Δ[0] K ≫ c)) ⟶
      Over.mk (pullback.snd (simplicialOvercategoryProjection (simplicialJoinInr Δ[0] K ≫ d)) F))
    (he : categoricalEquivalences e.left) :
    let p := simplicialOvercategoryProjection
      (SSet.const (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ d)) : (Δ[0] : SSet.{v}) ⟶ D)
    ∃ w : (pullback p F) _⦋0⦌, IsFinal (pullback p F) w ∧
      (pullback.snd p F).app (op ⦋0⦌) w = SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ c) := by
  intro p
  let i := simplicialJoinInr (Δ[0] : SSet.{v}) K
  let j := simplicialJoinInl (Δ[0] : SSet.{v}) K
  let pDiagram := simplicialOvercategoryProjection (i ≫ d)
  let pCone := simplicialOvercategoryProjection d
  have hapex : j ≫ d = SSet.const (SSet.yonedaEquiv (j ≫ d)) :=
    by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let wDiagram := simplicialOvercategoryRestrict_projection (p := d) i rfl
  let wApex := simplicialOvercategoryRestrict_projection (p := d) j hapex
  let rDiagram := baseChangeMap wDiagram F
  let rApex := baseChangeMap wApex F
  have hDiagram : trivialKanFibrations rDiagram :=
    trivialKanFibrations.of_isPullback (isPullback_baseChangeMap wDiagram F)
      ((Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict d).1 hd)
  have hApex : trivialKanFibrations rApex :=
    trivialKanFibrations.of_isPullback (isPullback_baseChangeMap wApex F)
      (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
        j (leftAnodyneExtensions_simplicialJoinInl_point K) hapex)
  have hRF {A : SSet.{v}} (a : A ⟶ D) :
      IsRightFibration (pullback.snd (simplicialOvercategoryProjection a) F) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.pullback_snd (simplicialOvercategoryProjection a) F
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection a)))
  let : (simplicialOvercategory (i ≫ c)).Quasicategory := quasicategory_simplicialOvercategory _
  let : InnerFibration (pullback.snd pDiagram F) := IsRightFibration.innerFibration (hRF (i ≫ d))
  let : InnerFibration (pullback.snd pCone F) := IsRightFibration.innerFibration (hRF d)
  let : InnerFibration (pullback.snd p F) :=
    IsRightFibration.innerFibration (hRF (SSet.const (SSet.yonedaEquiv (j ≫ d))))
  let : (pullback pDiagram F).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pDiagram F)
  let : (pullback pCone F).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pCone F)
  let : (pullback p F).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p F)
  let z := (simplicialOvercategoryVertexEquiv (i ≫ c)).symm ⟨c, rfl⟩
  have hz : IsFinal _ z := hc
  let f : simplicialOvercategory (i ≫ c) ⟶ pullback pDiagram F := e.left
  have hez : IsFinal (pullback pDiagram F) (e.left.app (op ⦋0⦌) z) :=
    (final_iff_of_categoryEquivalence (f := f) he z).1 hz
  have hDiagramRlp := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hDiagram)
  have hApexRlp := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hApex)
  obtain ⟨t, ht⟩ := surjective_app_of_rlp_monomorphisms hDiagramRlp (op ⦋0⦌)
    (e.left.app (op ⦋0⦌) z)
  have htFin : IsFinal (pullback pCone F) t :=
    (final_iff_of_categoryEquivalence (categoricalEquivalence_of_rlp_monomorphisms hDiagramRlp) t).2
      (by rw [ht]; exact hez)
  refine ⟨rApex.app (op ⦋0⦌) t,
    (final_iff_of_categoryEquivalence (categoricalEquivalence_of_rlp_monomorphisms hApexRlp) t).1 htFin, ?_⟩
  have happ {A B E : SSet.{v}} {f : A ⟶ B} {g : B ⟶ E} {h : A ⟶ E}
      (eq : f ≫ g = h) (x : A _⦋0⦌) :
      g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = h.app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) x
  exact (happ (baseChangeMap_snd wApex F) t).trans
    ((happ (baseChangeMap_snd wDiagram F) t).symm.trans
      ((congrArg ((pullback.snd pDiagram F).app (op ⦋0⦌)) ht).trans
        ((happ (Over.w e) z).trans (limitVertex_projection c))))

end HigherToposTheory.ToposShape

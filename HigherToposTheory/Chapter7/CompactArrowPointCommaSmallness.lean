module

public import HigherToposTheory.Chapter7.CompactArrowPointComma
public import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.RelativeCompactClassifierDescent

import HigherToposTheory.Chapter5.AccessibleCompactRanks
import HigherToposTheory.Chapter6.CompactLocalClassifierExistence
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall

/-!
# A common rank for compact constant display maps

The compact anima have a small model. Its image under a fixed constant functor,
together with a chosen target, therefore lies at a common regular compactness
rank. Pullback closure at that rank gives bounds on the associated display maps.
The classifier criterion isolates the further descent and uniform bound required
for étale-locally-constant compact display maps.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A single regular rank bounds the relative compactness of all compact constant
domains mapping to a fixed target. It can be taken above any prescribed cutoff. -/
theorem exists_common_relativeCompactRank_compactConstants {Y : SSet.{u + 1}} [Y.Quasicategory]
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (t : Y _⦋0⦌) (μ : Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ μ ≤ τ ∧
      ∀ (C : spaces.{u} _⦋0⦌) (_ : IsCompactObject.{u + 1, u} C)
        (f : Y.Edge (q.inverseImage.app (op ⦋0⦌) C) t),
        SSet.yonedaEquiv.symm f.edge ∈ relativelyKappaCompactArrows Y τ := by
  let κ : Cardinal.{u} := Cardinal.aleph0
  let A := kappaCompactObjects.{u + 1, u, u} spaces.{u} κ
  obtain ⟨D, hD, s, hs⟩ := isInfinityTopos_spaces.{u}.isPresentableQuasicategory.1.exists_smallModel_kappaCompactObjects κ
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory := (quasicategory_ulift_iff D).2 hD
  let : A.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let x (b : Option (D _⦋0⦌)) : Y _⦋0⦌ :=
    b.elim t (fun k ↦ (s ≫ A.ι ≫ q.inverseImage).app (op ⦋0⦌) (ULift.up k))
  obtain ⟨_, hAcc⟩ := q.sourceTopos.isPresentableQuasicategory.1.2
  obtain ⟨bound, _, hrank, hBound⟩ := exists_forall_isKappaCompactObject_of_small hAcc x
  obtain ⟨threshold, hPull⟩ := q.sourceTopos.exists_isPullbackClosedCompactObjects_threshold
  let τ := Order.succ (max bound (max threshold μ))
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (hrank.aleph0_le.trans (le_max_left _ _))
  have h₁ : bound ≤ τ := (le_max_left _ _).trans (Order.le_succ _)
  have h₂ : threshold ≤ τ := (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hμ : μ ≤ τ := (le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  refine ⟨τ, hτ, hμ, fun C hC f ↦ ?_⟩
  let C' : A.toSSet _⦋0⦌ := ⟨C, (mem_kappaCompactObjects_obj_zero C).2
    ((isCompactObject_iff_isKappaCompactObject C).1 hC)⟩
  obtain ⟨b, ⟨i⟩⟩ := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse s).1 hs).1.mem_essImage
    (HomotopyCategory.mk C')
  obtain ⟨⟨b⟩, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
  have hi : HomotopyCategory.mk (x (some b)) ≅
      HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) C) :=
    (mapHomotopyCategory (A.ι ≫ q.inverseImage)).mapIso i
  have hsC := ((hBound (some b)).of_le hτ h₁).of_iso hi
  let e := SSet.yonedaEquiv.symm f.edge
  have he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  have he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  change IsRelativelyKappaCompact.{u + 1, u, u} τ e
  apply isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed (hPull hτ h₂)
  · rw [he₀]
    dsimp only [e]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq, SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_const]
    exact hsC
  · rw [he₁]
    dsimp only [e]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq, SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_const]
    exact (hBound none).of_le hτ h₁

/-- A common relative-compactness bound, coproduct stability and effective-epi
descent give an object classifying the very same compact arrow class. -/
theorem exists_classifyingObject_etaleLocallyConstantCompactArrows_of_rank_and_descent
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (hCoproduct : IsCoproductStableArrowClass.{u + 1, u} (etaleLocallyConstantCompactArrows Y))
    (hDescent : DescendsAlongEffectiveEpimorphisms (etaleLocallyConstantCompactArrows Y))
    (hRank : ∀ μ : Cardinal.{u}, ∃ τ : Cardinal.{u}, τ.IsRegular ∧ μ ≤ τ ∧
      etaleLocallyConstantCompactArrows Y ⊆ relativelyKappaCompactArrows Y τ) :
    ∃ z : Y _⦋0⦌, IsClassifyingObject (etaleLocallyConstantCompactArrows Y) z := by
  let hPres := hY.isPresentableQuasicategory
  obtain ⟨κ, hκ⟩ := hPres.1.2
  obtain ⟨τ, hτ, hκτ, hBound⟩ := hRank κ
  have hPull := isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY
  apply (exists_classifyingObject_iff_rootLocal_and_essentiallySmall_of_universal
    hPres hY.hasSmallUniversalColimits hPull).2
  refine ⟨(hY.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms hPull hCoproduct).2 hDescent,
    fun z ↦ ?_⟩
  exact isEssentiallySmallQuasicategory_arrowClassSlice_relativelyKappaCompact
    hPres.1.1 hκ hY.admitsSmallColimits hY.hasSmallUniversalColimits hτ hκτ hBound z

end HigherToposTheory

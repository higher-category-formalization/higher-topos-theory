module

import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.InitialObjects

/-!
The cospan sends a point and an entire walking arrow to the source of the walking
isomorphism. Over the walking arrow, take the product with the walking isomorphism.
The two vertices over different ends of the arrow have different initiality.
-/

open CategoryTheory
open CategoryTheory.Limits hiding IsInitial
open HigherToposTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

namespace InitialObjectsHomotopyPullbacksExamples

noncomputable section

private abbrev Point := (Δ[0] : SSet.{0})
private abbrev Arrow := (Δ[1] : SSet.{0})
private abbrev Interval := coherentIso.{0}

private abbrev p : Point ⟶ Interval := coherentIso.sourceInclusion
private abbrev forgetArrow : Arrow ⟶ Point := stdSimplex.isTerminalObj₀.from _
private abbrev q : Arrow ⟶ Interval := forgetArrow ≫ p
private abbrev P := pullback (terminal.from Interval) (terminal.from Arrow)
private abbrev a : P ⟶ Point := stdSimplex.isTerminalObj₀.from _
private abbrev b : P ⟶ Arrow := pullback.snd _ _

private theorem point_initial (x : Point _⦋0⦌) : IsInitial Point x :=
  isInitial_iff_boundary.2 fun _ f _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩

private theorem b_rlp : (monomorphisms SSet.{0}).rlp b :=
  (monomorphisms SSet.{0}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    coherentIso.rlp_terminal_from

private theorem square : IsJoyalHomotopyCartesian a b p q := by
  let : Arrow.Quasicategory := quasicategory_stdSimplex 1
  let : Interval.Quasicategory := inferInstanceAs ((nerve WalkingIso).Quasicategory)
  let sq : CommSq a b p q := ⟨by
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext a (b ≫ forgetArrow)]⟩
  let gap := joyalPullbackGap sq p (𝟙 Arrow) (Category.comp_id p) (Category.id_comp q)
  have hgap : categoricalEquivalences gap := by
    have : IsIso (pullback.snd (𝟙 Interval) q) :=
      (IsPullback.of_hasPullback (𝟙 Interval) q).isIso_snd_of_isIso
    apply categoricalEquivalences.of_postcomp gap (pullback.snd (𝟙 Interval) q)
      (categoricalEquivalences.of_isIso _)
    simpa [gap] using categoricalEquivalence_of_rlp_monomorphisms b_rlp
  exact (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq p (𝟙 Arrow) (Category.comp_id p)
    (Category.id_comp q) (categoricalFibrations.id_mem _) coherentIso.categoricalEquivalence_sourceInclusion
    (categoricalEquivalences.id_mem _)).2 hgap

private abbrev endVertex (k : Fin 2) : Arrow _⦋0⦌ := stdSimplex.obj₀Equiv.symm k

private def vertex (k : Fin 2) : P _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const coherentIso.x₁) (SSet.const (endVertex k))
    (terminal.hom_ext _ _))

private theorem vertex_image (k : Fin 2) : b.app (op ⦋0⦌) (vertex k) = endVertex k := by
  rw [vertex, ← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]

-- The first vertex is initial, the second is not, and the original square has an initial vertex.
example : IsInitial P (vertex 0) ∧ ¬ IsInitial P (vertex 1) ∧ ∃ v, IsInitial P v := by
  let : Point.Quasicategory := quasicategory_stdSimplex 0
  let : Arrow.Quasicategory := quasicategory_stdSimplex 1
  let : Interval.Quasicategory := inferInstanceAs ((nerve WalkingIso).Quasicategory)
  let : InnerFibration b := ⟨fun _ _ i hi ↦ b_rlp i (innerHornInclusions_le_monomorphisms _ hi)⟩
  let : P.Quasicategory := quasicategory_of_innerFibration b
  have hp : PreservesInitialObjects p := fun x hx ↦
    (SimplicialMap.isHInitial_iff_isInitial _).1
      ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
          coherentIso.categoricalEquivalence_sourceInclusion) x).2
        (SimplicialMap.IsHInitial.of_isInitial hx))
  have hq : PreservesInitialObjects q := fun x _ ↦ hp _ (point_initial (forgetArrow.app _ x))
  have h₀ : IsInitial Arrow (endVertex 0) :=
    (SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero
  obtain ⟨detect, existsInitial⟩ := square.initialObjects
    ⟨stdSimplex.obj₀Equiv.symm 0, point_initial _⟩ ⟨endVertex 0, h₀⟩ hp hq
  refine ⟨(detect (vertex 0)).2 ⟨point_initial _, (vertex_image 0).symm ▸ h₀⟩, ?_, existsInitial⟩
  intro h
  have h₁ := ((detect (vertex 1)).1 h).2
  rw [vertex_image] at h₁
  exact not_isHInitial_stdSimplex_one (SimplicialMap.IsHInitial.of_isInitial h₁)

end

end InitialObjectsHomotopyPullbacksExamples

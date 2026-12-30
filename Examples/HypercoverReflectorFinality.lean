module

import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.HypercoverReflectorFinality
import Examples.SplitHypercoverResolution
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Reflecting the original two-open augmentation

On the open-set site of `Bool`, a split refinement of the two-open cover has no map back
from the terminal representable. The test follows its original augmentation through the
pointwise completion and through the chosen left adjoints. On the discrete three-point site,
we also pass to the slice over the proper two-point open and reflect an augmentation without
a strict section there.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverReflectorFinalityExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample SplitHypercoverResolutionExample
open LocalModelStructure StrictLocalLifting
open SSet.HomotopyCategory (homMk)

local notation "J" => Opens.grothendieckTopology Bool
local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" => SSet.Subcomplex.toSSet (hypercompletion Shv)

private theorem twoOpenCompletedAugmentation :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ G)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
      IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ∧
      IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι ∧
      IsIso (homMk ((completedHypercoverAugmentation p).map (a ≫ L))) ∧
      IsFinal Hyp ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf W)) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  let hX : IsTerminal (⊤ : Opens Bool) := isTerminalTop
  exact ⟨W, p, a, L, hp, ⟨refinement_no_global_section lift⟩, ha.adjunction, hL.adjunction,
    isIso_completedHypercoverAugmentation J hX hp.1 ha.adjunction hL.adjunction ha.leftExact hL.leftExact,
    isFinal_completedHypercoverPresheaf J hX hp.1 ha.adjunction hL.adjunction ha.leftExact hL.leftExact⟩

private abbrev Interval := (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})

private noncomputable def projectedInterval {D : SSet.{1}} {x y : D _⦋0⦌} (e : D.Edge x y) :
    Interval.op ⟶ D.op :=
  opFunctor.map ((uliftStdIso.{0, 1} ⦋1⦌).hom ≫ SSet.yonedaEquiv.symm e.edge)

private theorem projectedInterval_vertex {D : SSet.{1}} {x y : D _⦋0⦌} (e : D.Edge x y)
    (v : Interval.op _⦋0⦌) :
    (projectedInterval e).app (op ⦋0⦌) v = opObjEquiv.symm x ∨
      (projectedInterval e).app (op ⦋0⦌) v = opObjEquiv.symm y := by
  let t := SSet.yonedaEquiv.symm e.edge
  let u := (uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌) (opObjEquiv v)
  change opObjEquiv.symm (t.app (op ⦋0⦌) u) = opObjEquiv.symm x ∨
    opObjEquiv.symm (t.app (op ⦋0⦌) u) = opObjEquiv.symm y
  have hy : SSet.yonedaEquiv t = e.edge := Equiv.apply_symm_apply _ _
  obtain ⟨n, hn⟩ := stdSimplex.obj₀Equiv.symm.surjective u
  fin_cases n
  · left
    apply congrArg opObjEquiv.symm
    rw [← hn]
    change edgeSource t = x
    exact (edge_δ_one t).symm.trans ((congrArg (D.δ 1) hy).trans e.src_eq)
  · right
    apply congrArg opObjEquiv.symm
    rw [← hn]
    change edgeTarget t = y
    exact (edge_δ_zero t).symm.trans ((congrArg (D.δ 0) hy).trans e.tgt_eq)

private theorem twoOpenProjection :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ G)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv) (L : Shv ⟶ Hyp),
      IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
      ∀ v, IsInitial (Hyp).op
        ((projectedInterval (completedHypercoverAugmentation p) ≫ opFunctor.map (a ≫ L)).app
          (op ⦋0⦌) v) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  refine ⟨W, p, a, L, hp, ⟨refinement_no_global_section lift⟩, ?_⟩
  apply projectedHypercoversAreFinal J (show IsTerminal (⊤ : Opens Bool) from isTerminalTop)
    (projectedInterval (completedHypercoverAugmentation p)) _ ha.adjunction hL.adjunction
    ha.leftExact hL.leftExact
  intro v
  rcases projectedInterval_vertex (completedHypercoverAugmentation p) v with hv | hv
  · exact ⟨W, p, hp.1, hv⟩
  · exact ⟨G, 𝟙 G, (Split.id_isSplitHypercover _ J).1, hv⟩

private def twoPoints : Opens (Fin 3) := ⟨{0, 1}, isOpen_discrete _⟩

private def singletonOpen (x : Fin 3) : Opens (Fin 3) := ⟨{x}, isOpen_discrete _⟩

private theorem twoPoints_not_terminal : ¬ Nonempty (IsTerminal twoPoints) := by
  rintro ⟨h⟩
  have h₂ := (h.from (⊤ : Opens (Fin 3))).le (Set.mem_univ (2 : Fin 3))
  simp [twoPoints] at h₂

private def twoPointSieve : Sieve twoPoints where
  arrows V _ := V ≤ singletonOpen 0 ∨ V ≤ singletonOpen 1
  downward_closed := fun h g ↦ h.imp g.le.trans g.le.trans

local notation "J₃" => Opens.grothendieckTopology (Fin 3)

private theorem twoPointSieve_strictLocalAcyclic :
    StrictLocalAcyclic J₃ (sieveSimplicialInclusion twoPointSieve) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b _
  let t : T ⟶ twoPoints :=
    b.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  refine ⟨twoPointSieve.pullback t, ?_, ?_⟩
  · rw [Opens.mem_grothendieckTopology]
    intro x hx
    have hx' : x = 0 ∨ x = 1 := by
      simpa [twoPoints] using t.le hx
    have hle : singletonOpen x ≤ T := by
      intro y hy
      have : y = x := hy
      simpa only [this] using hx
    refine ⟨singletonOpen x, homOfLE hle, ?_, rfl⟩
    change singletonOpen x ≤ singletonOpen 0 ∨ singletonOpen x ≤ singletonOpen 1
    rcases hx' with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
  · intro V g hg
    let : Subsingleton (twoPointSieve.functor.obj (op V)) :=
      inferInstanceAs (Subsingleton {f : V ⟶ twoPoints // twoPointSieve f})
    let : Subsingleton ((yoneda.obj twoPoints).obj (op V)) :=
      inferInstanceAs (Subsingleton (V ⟶ twoPoints))
    exact ⟨constMap (⟨g ≫ t, hg⟩ : twoPointSieve.functor.obj (op V)),
      hom_ext_const _ _, hom_ext_const _ _⟩

local notation "SliceJ" => GrothendieckTopology.over J₃ twoPoints
local notation "SliceShv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology SliceJ))
local notation "SliceHyp" => SSet.Subcomplex.toSSet (hypercompletion SliceShv)

/-- Reflect the original moving augmentation on the literal slice over the two-point open. -/
private theorem properOpenSliceAugmentation :
    ¬ Nonempty (IsTerminal twoPoints) ∧
      ∃ (W : (Opens (Fin 3))ᵒᵖ ⥤ SSet.{0}) (p : W ⟶ representableSSet twoPoints)
        (a : presheaves (nerve (Over twoPoints)) ⟶ SliceShv) (L : SliceShv ⟶ SliceHyp),
        IsSplitHypercover J₃ p ∧
        IsEmpty (representableSSet (Over.mk (𝟙 twoPoints)) ⟶
          pullback (Functor.whiskerLeft (Over.forget twoPoints).op p)
            (representableSliceSection twoPoints)) ∧
        IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology SliceJ)).ι ∧
        IsQuasicategoryLeftAdjoint L (hypercompletion SliceShv).ι ∧
        IsIso (homMk ((completedHypercoverAugmentation (representableSliceAugmentation p)).map
          (a ≫ L))) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology SliceJ)
  let : (SliceShv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology SliceJ)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, r, hp, _⟩ := SplitHypercoverResolution.hasSplitResolutions J₃ twoPoints
    _ _ twoPointSieve_strictLocalAcyclic
  have ⟨_, _, he⟩ := reflected_representableSliceAugmentation J₃ hp.1
    ha.adjunction hL.adjunction ha.leftExact hL.leftExact
  refine ⟨twoPoints_not_terminal, W, p, a, L, hp, ⟨?_⟩, ha.adjunction, hL.adjunction, he⟩
  intro s
  let T := Over.mk (𝟙 twoPoints)
  let q := (s ≫ pullback.fst _ _).app (op T) ≫ r.app (op twoPoints)
  have h := (q.app (op ⦋0⦌) (𝟙 T)).property
  change twoPoints ≤ singletonOpen 0 ∨ twoPoints ≤ singletonOpen 1 at h
  rcases h with h | h
  · have h₁ := h (show (1 : Fin 3) ∈ twoPoints from by simp [twoPoints])
    simp [singletonOpen] at h₁
  · have h₀ := h (show (0 : Fin 3) ∈ twoPoints from by simp [twoPoints])
    simp [singletonOpen] at h₀

end HigherToposTheory.HypercoverReflectorFinalityExample

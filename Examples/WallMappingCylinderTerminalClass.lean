module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.WallMappingCylinderCoverCone
import HigherToposTheory.Chapter5.WallRelativeCoverCokernelEuler
import all HigherToposTheory.Chapter5.WallNormalizedChainDomination
import Mathlib.Data.ZMod.Defs

/-!
# The terminal Wall criterion for a fold of discrete vertices

The stage map sends three vertices onto two, identifying the first and third.
Its section gives exactness in degree zero, and the terminal criterion applies
to degree-one homology of the actual two-sheeted covering-chain cokernel.
-/

open CategoryTheory Limits HomologicalComplex Opposite Simplicial SSet

namespace HigherToposTheory.Examples.WallMappingCylinderTerminalClass

private abbrev discrete (A : Type) : SSet := (discreteKan A).obj

private def fold : discrete (Fin 3) ⟶ discrete Bool :=
  (discreteKanFunctor.map (TypeCat.ofHom fun i : Fin 3 ↦ decide (i = 1))).hom

private def sectionMap : discrete Bool ⟶ discrete (Fin 3) :=
  (discreteKanFunctor.map (TypeCat.ofHom fun b : Bool ↦ if b then 1 else 0)).hom

private abbrev G := Multiplicative (ZMod 2)

private def classifier : discrete Bool ⟶ BG G :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

private noncomputable abbrev relativeChains :=
  cokernel (coverNormalizedChainComplexMap (mappingCylinderPair fold).hom (cylProj fold ≫ classifier))

private instance (A : Type) : (discrete A).HasDimensionLT 1 :=
  ⟨fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Set.eq_univ_of_forall fun x ↦ (discrete A).σ_mem_degenerate (0 : Fin (k + 1)) x⟩

private instance (A : Type) [Finite A] : (discrete A).Finite :=
  finite_of_hasDimensionLT (discrete A) 1 fun n _ ↦ by
    let : Finite ((discrete A) _⦋n⦌) := inferInstanceAs (Finite A)
    exact Subtype.finite

private theorem relativeExactAtZero : relativeChains.ExactAt 0 := by
  let : (discrete Bool).KanComplex := (discreteKan Bool).property
  let φ := coverNormalizedChainComplexMap fold classifier
  have hSection : sectionMap ≫ fold = 𝟙 (discrete Bool) := by
    ext n b
    cases b <;> rfl
  have hSplit : coverNormalizedChainComplexMap sectionMap (fold ≫ classifier) ≫ φ =
      𝟙 (coverNormalizedChainComplex classifier) := by
    change coverNormalizedChainComplexMap sectionMap (fold ≫ classifier) ≫
      coverNormalizedChainComplexMap fold classifier = _
    rw [← normalizedCoverMap_comp]
    have h := congrArg (fun g : discrete Bool ⟶ discrete Bool ↦
      show coverNormalizedChainComplex classifier ⟶ coverNormalizedChainComplex classifier from
        coverNormalizedChainComplexMap g classifier) hSection
    exact h.trans (normalizedCoverMap_id classifier)
  let σ : (coverNormalizedChainComplex classifier).X 0 ⟶ _ :=
    (coverNormalizedChainComplexMap sectionMap (fold ≫ classifier)).f 0
  have hSplitAtZero : σ ≫ φ.f 0 = 𝟙 _ :=
    congrArg (fun g : coverNormalizedChainComplex classifier ⟶ _ ↦ g.f 0) hSplit
  have : Epi (φ.f 0) := epi_of_epi_fac hSplitAtZero
  have : Epi (homotopyCofiber.inrX φ 0) :=
    epi_of_epi_fac (homotopyCofiber.sndX_inrX φ 0 (by decide))
  have : Epi ((homotopyCofiber φ).d 1 0) :=
    epi_of_epi_fac (homotopyCofiber.inlX_d' φ 1 0 (by decide) (by decide))
  have hCone : (homotopyCofiber φ).ExactAt 0 := by
    refine ((homotopyCofiber φ).exactAt_iff' (i := 1) (j := 0) (k := 0) (ChainComplex.prev ℕ 0)
      ChainComplex.next_nat_zero).2 ?_
    exact (ShortComplex.exact_iff_epi _ ((homotopyCofiber φ).shape 0 0 (by decide))).2
      (inferInstanceAs (Epi ((homotopyCofiber φ).d 1 0)))
  rw [exactAt_iff_isZero_homology]
  exact hCone.isZero_homology.of_iso (mappingCylinderCoverCokernelHomologyIso fold classifier 0)

example :
    ¬ Mono fold ∧
      fold.app (op ⦋0⦌) (0 : Fin 3) ≠ fold.app (op ⦋0⦌) (1 : Fin 3) ∧
      Module.IsStablyFree (MonoidAlgebra ℤ G) (relativeChains.homology 1) := by
  refine ⟨?_, Bool.false_ne_true, ?_⟩
  · intro hMono
    have hApp := (NatTrans.mono_iff_mono_app fold).1 hMono (op ⦋0⦌)
    exact (by decide : (0 : Fin 3) ≠ 2) ((mono_iff_injective _).1 hApp rfl)
  let X := discreteKan Bool
  have hX : IsCompactObject.{1, 0} (spaces.ofKan X) :=
    (isCompactObject_spaces_iff X).2 ⟨X.obj, inferInstance, ⟨Retract.refl _⟩⟩
  have hExact (j : ℕ) (hj : j < 1) : relativeChains.ExactAt j := by
    obtain rfl := Nat.lt_one_iff.mp hj
    exact relativeExactAtZero
  have hBound := coverNormalizedChainComplex_subsingleton_of_hasDimensionLT classifier 1
  have hSupport (j : ℕ) (hj : 2 ≤ j) := hBound j (Nat.le_trans (by decide) hj)
  apply (normalizedCoverWallObstruction_eq_zero_iff_stablyFree_mappingCylinderCoverCokernel_homology
    X hX fold classifier (HomotopyEquiv.refl (coverNormalizedChainComplex classifier))
    1 hSupport hExact).mp
  rw [← wallEulerChar_eq_normalizedCoverWallObstruction X hX classifier 2 hSupport (𝟙 _) inferInstance]
  exact wallEulerChar_eq_zero_of_free _ _

end HigherToposTheory.Examples.WallMappingCylinderTerminalClass

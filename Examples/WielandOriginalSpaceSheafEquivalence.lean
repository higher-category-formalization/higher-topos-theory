module

import HigherToposTheory.Chapter7.WielandOriginalSpaceSheafEquivalence
import all HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.WielandProfiniteSite SieveComponents
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_homotopyPostcomp
  homEdge_homotopyPrecomp)
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandOriginalSpaceSheafEquivalence

noncomputable section

private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev i := orbitInclusion 2
private abbrev X := i.obj U
private abbrev τ : X ⟶ X := i.map (translate 1 1)
private abbrev j := (SiteSheaves.sheavesOnSite (finiteInfinityTopology 2)).ι

private theorem unitTarget
    (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    ((finiteSheafOrbitRestriction 2 ≫ chosenOrbitSheafRightExtension 2) ≫ j).app (op ⦋0⦌) G =
      (orbitRestriction 2 ≫ orbitRightExtension 2).app (op ⦋0⦌) G.val := by
  have hComp : (finiteSheafOrbitRestriction 2 ≫ chosenOrbitSheafRightExtension 2) ≫ j =
      j ≫ (orbitRestriction 2 ≫ orbitRightExtension 2) := by
    rw [Category.assoc, chosenOrbitSheafRightExtension_ι, finiteSheafOrbitRestriction_ι_assoc]
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) G) hComp

/-- The lifted unit recovers restriction along the nonidentity translation of
the level-one orbit at prime two. -/
example (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    ∃ η : SSet.Homotopy (𝟙 (finiteInfinitySheaves 2))
        (finiteSheafOrbitRestriction 2 ≫ chosenOrbitSheafRightExtension 2),
      let g := HomotopyCategory.mk G.val
      let F := (mapHomotopyCategory (orbitRestriction 2)).obj g
      homMk ((((homEdge η G).map j).ofEq rfl (unitTarget G)).map
        (presheaves.evaluation (C := nerve (FiniteSite 2)) (nerveEquiv.symm X))) ≫
        orbitRightExtensionProjection 2 (R := orbitRightExtension 2)
          (orbitRightExtensionHoAdjunction 2) F τ = orbitProbeRestriction 2 g τ ∧
      τ ≠ 𝟙 X := by
  obtain ⟨η, hη, _⟩ := exists_finiteSheafRestrictionUnit 2
  have he : ((homEdge η G).map j).edge = ((orbitRightExtensionUnit 2).component G.val).edge := by
    rw [← homEdge_homotopyPostcomp]
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda]
    refine (congrArg (_ ≫ ·) hη).trans ?_
    rw [← homEdge_yoneda]
    unfold finiteSheafOrbitRightExtensionUnit
    rw [homEdge_homotopyPrecomp, homEdge_yoneda]
    exact ((orbitRightExtensionUnit 2).component_yoneda G.val).symm
  refine ⟨η, ?_, ?_⟩
  · have hEdge : ((homEdge η G).map j).ofEq rfl (unitTarget G) =
        (orbitRightExtensionUnit 2).component G.val := Edge.ext he
    dsimp only
    rw [hEdge]
    exact orbitRightExtensionUnit_eval_comp_projection 2 G τ
  · intro ht
    have ht' : τ = i.map (𝟙 U) := ht.trans (i.map_id U).symm
    have hv := congrArg (fun f : U ⟶ U ↦ f.toFun 0) (i.map_injective ht')
    change (translate 1 1 : U ⟶ U).toFun 0 = (0 : ZMod (2 ^ 1)) at hv
    rw [translate_zero_apply] at hv
    exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hv

end

end HigherToposTheoryExamples.WielandOriginalSpaceSheafEquivalence

module

import HigherToposTheory.Chapter5.WallCoveredRetargeting

/-!
# Retargeting two realized triangles over an infinite cyclic group

A pair of actual disks attached at the same vertex gives the covered
retargeting square over the original classifying space.
-/

open CategoryTheory HomologicalComplex SSet
open scoped Simplicial

namespace HigherToposTheory.RelativeDiskAttachment

private abbrev Deck := Multiplicative ℤ

private noncomputable def originalMap : (Δ[0] : SSet.{0}) ⟶ BG Deck :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star Deck))

private noncomputable def twoTriangles :
    Bool → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair originalMap)) 2 :=
  let vertex : toTop.obj (Δ[0] : SSet.{0}) := default
  fun _ ↦ Arrow.homMk
    (TopCat.ofHom (ContinuousMap.const _ vertex))
    (TopCat.ofHom (ContinuousMap.const _ (RealizedMappingCylinder.source originalMap vertex)))
    (by ext x; rfl)

private theorem twoTrianglesModel : FiniteCellAssembly.Model (toTop.obj (Δ[0] : SSet.{0})) :=
  @FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex
    _ (realizationCW (Δ[0] : SSet.{0})) (finite_realizationCWCells _)

example (β : TopCat.toSSet.obj (toTop.obj (BG Deck)) ⟶ BG Deck) :
    let extendToCyl : attachment twoTriangles ⟶ toTop.obj (mappingCylinder originalMap) :=
      extend twoTriangles
    let a := TopCat.toSSet.map extendToCyl
    let v := TopCat.toSSet.map (RealizedMappingCylinder.projection originalMap)
    let η := sSetTopAdj.unit.app (BG Deck)
    ∃ K : SSet.{0}, K.Finite ∧ ∃ g : K ⟶ BG Deck,
      ∃ (l : HomotopyEquiv (coverNormalizedChainComplex (g ≫ η ≫ β))
            (coverNormalizedChainComplex ((a ≫ v) ≫ β)))
        (r : HomotopyEquiv (coverNormalizedChainComplex (η ≫ β)) (coverNormalizedChainComplex β)),
        Nonempty (_root_.Homotopy
          (coverNormalizedChainComplexMap g (η ≫ β) ≫ r.hom)
          (l.hom ≫ coverNormalizedChainComplexMap (a ≫ v) β)) := by
  obtain ⟨K, hK, _, g, _, l, r, _, _, h⟩ :=
    exists_finiteAttachmentCoveredRetargeting twoTriangles twoTrianglesModel β
  exact ⟨K, hK, g, l, r, h⟩

example (β : TopCat.toSSet.obj (toTop.obj (BG Deck)) ⟶ BG Deck) (k : ℕ) :
    let extendToCyl : attachment twoTriangles ⟶ toTop.obj (mappingCylinder originalMap) :=
      extend twoTriangles
    let a := TopCat.toSSet.map extendToCyl
    let v := TopCat.toSSet.map (RealizedMappingCylinder.projection originalMap)
    let η := sSetTopAdj.unit.app (BG Deck)
    ∃ K : SSet.{0}, K.Finite ∧ ∃ g : K ⟶ BG Deck,
      Nonempty ((homotopyCofiber (coverNormalizedChainComplexMap g (η ≫ β))).homology k ≅
        (homotopyCofiber (coverNormalizedChainComplexMap a (v ≫ β))).homology k) := by
  obtain ⟨K, hK, _, g, _, q, hq⟩ :=
    exists_finiteAttachmentCoveredConeQuasiIso twoTriangles twoTrianglesModel β
  let _ := hq
  exact ⟨K, hK, g, ⟨isoOfQuasiIsoAt q k⟩⟩

end HigherToposTheory.RelativeDiskAttachment

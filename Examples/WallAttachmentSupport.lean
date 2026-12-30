module

import HigherToposTheory.Chapter5.WallAttachmentSupport
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# The finite free model after attaching two triangles to an interval

The two copies are attached along the boundary of a degeneracy of the interval.
One of the edges of each triangle maps onto the interval. The original
target is the Kan replacement of the interval.
-/

open CategoryTheory Convexity HomologicalComplex SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.WallAttachmentSupportExample

open RelativeDiskAttachment

noncomputable section

private abbrev segment : SSet.{0} := Δ[1]
private abbrev target := kanReplacement.obj segment
private abbrev f : segment ⟶ target := kanReplacementUnit.app segment
private abbrev collapse : (Δ[2] : SSet.{0}) ⟶ segment := stdSimplex.σ (0 : Fin 2)

private def disks : Bool → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) 2 :=
  fun _ ↦ Arrow.homMk (toTop.map ((simplexDiskPair 2).hom ≫ collapse))
    (toTop.map collapse ≫ RealizedMappingCylinder.source f)
    (by exact toTop.map_comp_assoc _ _ _)

private def endpoint (i : Fin 2) : toTop.obj segment :=
  (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm (StdSimplex.single i)

private def boundaryPoint (i : Fin 2) : toTop.obj (simplexDiskPair.{0} 2).left :=
  toTop.map (boundary.ι (0 : Fin 3)) (endpoint i)

/-- The moving boundaries extend the degree-one model to a model zero from degree
three on the same finite retargeting that compares the relative covering cones. -/
theorem twoTriangles_finiteFreeModel
    (β : TopCat.toSSet.obj (toTop.obj target) ⟶ BG (Multiplicative ℤ)) :
    let R := MonoidAlgebra ℤ (Multiplicative ℤ)
    (disks false).left (boundaryPoint 0) ≠ (disks false).left (boundaryPoint 1) ∧
      ∃ K : SSet.{0}, K.Finite ∧ ∃ g : K ⟶ target,
        ∃ Q : ChainComplex (ModuleCat R) ℕ,
          Nonempty (HomotopyEquiv
            (coverNormalizedChainComplex (g ≫ sSetTopAdj.unit.app target ≫ β)) Q) ∧
          (∀ k, Module.Finite R (Q.X k)) ∧ (∀ k, Module.Free R (Q.X k)) ∧
          (∀ k ≥ 3, Subsingleton (Q.X k)) ∧
          ∃ q : homotopyCofiber (coverNormalizedChainComplexMap g (sSetTopAdj.unit.app target ≫ β)) ⟶
              homotopyCofiber (coverNormalizedChainComplexMap (TopCat.toSSet.map (extend disks))
                (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ β)),
            QuasiIso q := by
  constructor
  · have hPoint (i : Fin 2) : (disks false).left (boundaryPoint i) = endpoint i := by
      change toTop.map ((boundary 2).ι ≫ collapse)
        (toTop.map (boundary.ι (0 : Fin 3)) (endpoint i)) = _
      rw [← toTop.map_comp_apply, ← Category.assoc, boundary.ι_ι,
        show stdSimplex.δ (0 : Fin 3) ≫ collapse = 𝟙 _ from
          stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))]
      exact ConcreteCategory.congr_hom (toTop.map_id segment) (endpoint i)
    rw [hPoint, hPoint]
    exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
      (StdSimplex.single_injective ((SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.injective h))
  · let : target.KanComplex := kanComplex_kanReplacement _
    let cw := realizationCW segment
    let : Finite cw.Cells := finite_realizationCWCells segment
    have hModel := FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex cw
    obtain ⟨K, hK, e, g, hg, q, hq⟩ := exists_finiteAttachmentCoveredConeQuasiIso disks hModel β
    let α := f ≫ sSetTopAdj.unit.app target ≫ β
    obtain ⟨Q, hQ, hFin, hFree, hBound⟩ :=
      retargetedAttachment_finiteFreeModel (N := 2) disks hModel β e g hg
        (HomotopyEquiv.ofIso (Iso.refl (coverNormalizedChainComplex α)))
        (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
        (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT α 2)
    exact ⟨K, hK, g, Q, hQ, hFin, hFree, fun k hk ↦ hBound k (by omega), q, hq⟩

end

end HigherToposTheory.WallAttachmentSupportExample

module

import HigherToposTheory.Chapter5.WallPiOneAssembly
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Covering.FundamentalGroupCircle

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial Topology

namespace WallPiOneAssemblyExample

private theorem circleCompact : IsCompactObject.{1, 0} (spaces.ofKan circleKan.{0}) :=
  isCompactObject_circleKan

private theorem circlePathConnected : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := by
  let d₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let d₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let f : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} := coequalizer.π d₀ d₁
  have hf : Epi (toTop.map f) :=
    epi_of_isColimit_cofork (isColimitOfHasCoequalizerOfPreservesColimit toTop d₀ d₁)
  let : PathConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.pathConnectedSpace
  let : PathConnectedSpace (toTop.obj simplicialLoopCircle.{0}) :=
    ((TopCat.epi_iff_surjective _).1 hf).pathConnectedSpace (toTop.map f).hom.continuous
  obtain ⟨g, hg⟩ := exists_geometricWeakEquivalence_circleKan.{0}
  change IsWeakHomotopyEquivalence (toTop.map g).hom at hg
  let e := Equiv.ofBijective _ hg.1
  exact pathConnectedSpace_iff_zerothHomotopy.2
    ⟨Nonempty.map e inferInstance, e.symm.injective.subsingleton⟩

private theorem circleNotFinite : ¬ circleKan.{0}.obj.Finite := by
  intro h
  let := circleKan.{0}.property
  exact (isEmpty_retract_circleKan_of_finite_kanComplex circleKan.{0}.obj).false (Retract.refl _)

/-- The original Kan replacement has a nontrivial realized fundamental group at every point. -/
private theorem circleFundamentalGroupNontrivial (x : toTop.obj circleKan.{0}.obj) :
    Nontrivial (FundamentalGroup (toTop.obj circleKan.{0}.obj) x) := by
  obtain ⟨g, hg⟩ := exists_geometricWeakEquivalence_circleKan.{0}
  change IsWeakHomotopyEquivalence (toTop.map g).hom at hg
  let a : toTop.obj simplicialLoopCircle.{0} := realizedCircleIso.inv 0
  have hCircle := isWeakHomotopyEquivalence_of_isIso realizedCircleIso.hom
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circlePathConnected
  let e :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (toTop.map g a) x).symm.trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
        ((hg.groupIso a 0).symm.trans
          ((hCircle.groupIso a 0).trans
            (HomotopyGroup.pi1MulEquivFundamentalGroup.trans
              (AddCircle.windingNumberIso (realizedCircleIso.hom a))))))
  exact e.symm.injective.nontrivial

/-- At any chosen point of the original infinite Kan replacement of the circle, the
assembled theorem gives a finite source with a realized fundamental group isomorphism
at its selected basepoint, a path to the chosen point, and a continuous homotopy section.
The target fundamental group at the image of the selected basepoint is nontrivial. -/
theorem circleFinitePiOneSource (x : toTop.obj circleKan.{0}.obj) :
    ¬ circleKan.{0}.obj.Finite ∧
      ∃ K : SSet.{0}, K.Finite ∧ PathConnectedSpace (toTop.obj K) ∧
        ∃ (f : K ⟶ circleKan.{0}.obj) (k : toTop.obj K),
          Function.Bijective (FundamentalGroup.map (toTop.map f).hom k) ∧
          Nontrivial (FundamentalGroup (toTop.obj circleKan.{0}.obj) (toTop.map f k)) ∧
          Nonempty (Path (toTop.map f k) x) ∧
          ∃ s : C(toTop.obj circleKan.{0}.obj, toTop.obj K),
            Nonempty (ContinuousMap.Homotopy ((toTop.map f).hom.comp s) (ContinuousMap.id _)) := by
  let : PathConnectedSpace (toTop.obj circleKan.{0}.obj) := circlePathConnected
  obtain ⟨K, hK, hconn, f, k, ⟨p⟩, hπ, s, ⟨H⟩⟩ :=
    WallPiOneAssembly.exists_finite_piOneSource_of_isCompactObject circleKan.{0} circleCompact x
  exact ⟨circleNotFinite, K, hK, hconn, f, k, hπ,
    circleFundamentalGroupNontrivial (toTop.map f k), ⟨p⟩, s, ⟨H⟩⟩

end WallPiOneAssemblyExample

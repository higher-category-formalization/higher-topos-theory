module

import HigherToposTheory.Chapter5.WallPiOneAssembly
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import all HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import Mathlib.Topology.Covering.FundamentalGroupCircle

open CategoryTheory SSet
open scoped Topology unitInterval

namespace HigherToposTheory.WallPiOneAssembly

private abbrev Circle := AddCircle (1 : ℝ)

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private noncomputable def singularCircle : KanCat.{0} :=
  ⟨TopCat.toSSet.obj (TopCat.of Circle),
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex Circle⟩

private theorem compact_singularCircle :
    IsCompactObject.{1, 0} (spaces.ofKan singularCircle) := by
  let : simplicialCircle.Finite := finite_simplicialLoopCircle
  exact isCompactObject_spaces_of_finite (Y := simplicialCircle) singularCircle
    (sSetTopAdj.unit.app simplicialCircle ≫ TopCat.toSSet.map realizedCircleIso.hom)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_unit _)
      (MorphismProperty.of_isIso _ _))

/-- At any prescribed point of the singular circle, the finite-source map carries a loop
whose realized image moves and has winding number one. -/
example (x : toTop.obj singularCircle.obj) :
    ∃ (K : SSet.{0}) (_ : K.Finite) (f : K ⟶ singularCircle.obj) (k : toTop.obj K),
      Joined (toTop.map f k) x ∧
      ∃ (p : Path k k) (t : I),
        toTop.map f (p t) ≠ toTop.map f k ∧
        AddCircle.windingNumber
          (FundamentalGroup.map
            (additiveCircleSingularCounitHomotopyEquiv 1 one_pos).toFun (toTop.map f k)
            (FundamentalGroup.map (toTop.map f).hom k
              (FundamentalGroup.fromPath (.mk p)))) = 1 := by
  let e := additiveCircleSingularCounitHomotopyEquiv 1 one_pos
  let : PathConnectedSpace (toTop.obj singularCircle.obj) := by
    refine ⟨⟨x⟩, fun b c ↦ ?_⟩
    obtain ⟨H⟩ := e.left_inv
    exact (show Joined (e.symm (e b)) b from ⟨H.evalAt b⟩).symm.trans
      (((PathConnectedSpace.joined (e b) (e c)).map e.invFun.continuous).trans ⟨H.evalAt c⟩)
  obtain ⟨K, hK, _, f, k, hx, hf, _⟩ :=
    exists_finite_piOneSource_of_isCompactObject singularCircle compact_singularCircle x
  let fπ := FundamentalGroup.map (toTop.map f).hom k
  let eπ := FundamentalGroup.map e.toFun (toTop.map f k)
  let winding := AddCircle.windingNumberIso (e (toTop.map f k))
  obtain ⟨r, hr⟩ := (winding.surjective.comp
    ((fundamentalGroup_map_bijective_of_homotopyEquiv e _).surjective.comp hf.surjective))
    (Multiplicative.ofAdd (1 : ℤ))
  change winding (eπ (fπ r)) = _ at hr
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective r.toPath
  have hpr : FundamentalGroup.fromPath (.mk p) = r := CategoryTheory.End.ext hp
  have hmove : ∃ t, toTop.map f (p t) ≠ toTop.map f k := by
    by_contra! hstill
    have hpconst : p.map (toTop.map f).hom.continuous = Path.refl (toTop.map f k) := by
      ext t
      exact hstill t
    have hfconst : fπ r = 1 := by
      rw [← hpr]
      apply CategoryTheory.End.ext
      change Path.Homotopic.Quotient.mk (p.map (toTop.map f).hom.continuous) =
        Path.Homotopic.Quotient.mk (Path.refl (toTop.map f k))
      rw [hpconst]
    have hzero : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) := by
      calc
        1 = winding 1 := (map_one winding).symm
        _ = winding (eπ 1) := congrArg (fun b ↦ winding b) (map_one eπ).symm
        _ = winding (eπ (fπ r)) := congrArg (fun b ↦ winding (eπ b)) hfconst.symm
        _ = _ := hr
    have hzeroInt : (0 : ℤ) = 1 := congrArg (fun m : Multiplicative ℤ ↦ m.toAdd) hzero
    exact zero_ne_one hzeroInt
  obtain ⟨t, ht⟩ := hmove
  refine ⟨K, hK, f, k, hx, p, t, ht, ?_⟩
  rw [hpr]
  exact congrArg Multiplicative.toAdd hr

end HigherToposTheory.WallPiOneAssembly

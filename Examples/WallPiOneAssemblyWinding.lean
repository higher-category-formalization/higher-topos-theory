module

import HigherToposTheory.Chapter5.WallPiOneAssembly
import HigherToposTheory.Chapter5.FiniteFundamentalGroup
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import all HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import Mathlib.Topology.Covering.FundamentalGroupCircle

open CategoryTheory SSet
open scoped Simplicial Topology unitInterval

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

/-- At any prescribed point of the singular circle, the vertex-based finite source carries
a simplicial endomorphism with nontrivial image and a realized loop of winding number one. -/
example (x : toTop.obj singularCircle.obj) :
    ∃ (K : SSet.{0}) (_ : K.Finite) (f : K ⟶ singularCircle.obj) (b : K _⦋0⦌),
      Joined (toTop.map f (realizedVertex b)) x ∧
      ∃ a : End (SSet.FundamentalGroupoid.mk b),
        (SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk b) a ≠ 1 ∧
        ∃ (p : Path (realizedVertex b) (realizedVertex b)) (t : I),
          realizedFundamentalGroupMulEquiv K b a = FundamentalGroup.fromPath (.mk p) ∧
          toTop.map f (p t) ≠ toTop.map f (realizedVertex b) ∧
          AddCircle.windingNumber
            (FundamentalGroup.map (additiveCircleSingularCounitHomotopyEquiv 1 one_pos).toFun
              (toTop.map f (realizedVertex b))
              (FundamentalGroup.map (toTop.map f).hom (realizedVertex b)
                (FundamentalGroup.fromPath (.mk p)))) = 1 := by
  let e := additiveCircleSingularCounitHomotopyEquiv 1 one_pos
  let : PathConnectedSpace (toTop.obj singularCircle.obj) := by
    refine ⟨⟨x⟩, fun b c ↦ ?_⟩
    obtain ⟨H⟩ := e.left_inv
    exact (show Joined (e.symm (e b)) b from ⟨H.evalAt b⟩).symm.trans
      (((PathConnectedSpace.joined (e b) (e c)).map e.invFun.continuous).trans ⟨H.evalAt c⟩)
  obtain ⟨K, hK, _, f, b, hx, hf, _⟩ :=
    exists_finite_simplicialPiOneSource_of_isCompactObject singularCircle compact_singularCircle x
  let k := realizedVertex b
  let fπ := FundamentalGroup.map (toTop.map f).hom k
  let g := (SSet.mapFundamentalGroupoid f).mapEnd (SSet.FundamentalGroupoid.mk b)
  let h := (bijective_mapFundamentalGroupoid_mapEnd_iff_realized f b).1 hf
  let eπ := FundamentalGroup.map e.toFun (toTop.map f k)
  let winding := AddCircle.windingNumberIso (e (toTop.map f k))
  obtain ⟨r, hr⟩ := (winding.surjective.comp
    ((fundamentalGroup_map_bijective_of_homotopyEquiv e _).surjective.comp h.surjective))
    (Multiplicative.ofAdd (1 : ℤ))
  change winding (eπ (fπ r)) = _ at hr
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective r.toPath
  have hpr : FundamentalGroup.fromPath (.mk p) = r := CategoryTheory.End.ext hp
  obtain ⟨a, ha⟩ := (realizedFundamentalGroupMulEquiv K b).surjective r
  have hnonzero : fπ r ≠ 1 := by
    intro hz
    have he : winding (eπ (fπ r)) = 1 :=
      (congrArg (fun z ↦ winding (eπ z)) hz).trans
        ((congrArg (fun z ↦ winding z) (map_one eπ)).trans (map_one winding))
    exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd (hr.symm.trans he))
  have hnontrivial : g a ≠ 1 := by
    intro hg
    have ha₁ : a = 1 := hf.injective (hg.trans (map_one g).symm)
    apply hnonzero
    rw [← ha, ha₁, map_one, map_one]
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
    exact hnonzero hfconst
  obtain ⟨t, ht⟩ := hmove
  refine ⟨K, hK, f, b, hx, a, hnontrivial, p, t, ha.trans hpr.symm, ht, ?_⟩
  rw [hpr]
  exact congrArg Multiplicative.toAdd hr

end HigherToposTheory.WallPiOneAssembly

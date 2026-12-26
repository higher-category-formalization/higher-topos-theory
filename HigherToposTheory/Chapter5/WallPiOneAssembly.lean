module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

import HigherToposTheory.Chapter5.DiskAttachmentFundamentalGroup
import HigherToposTheory.Chapter5.FiniteFundamentalGroup
import HigherToposTheory.Chapter5.FiniteKanFundamentalGroupModels
import HigherToposTheory.Chapter5.FiniteNormalKernel
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.WallPiOneDomination
import HigherToposTheory.Chapter5.WallPiOneKillRelator
import HigherToposTheory.Chapter5.WallRelatorDisk

/-!
# A finite source inducing an isomorphism on fundamental groups

The finite-source step for the Wall converse of
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
attaches finitely many 2-disks to a finite connected subcomplex. The attaching loops
normally generate the kernel of the induced map on fundamental groups. This is the
construction in [Wall, *Finiteness Conditions for CW-Complexes*, §1, p. 60](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=6).
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra SSet
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.WallPiOneAssembly

open RelativeDiskAttachment

/-- The finite source maps to the original target, with a path from its realized basepoint
to the prescribed point and a continuous homotopy section. -/
def HasFinitePiOneSource (X : SSet.{u}) (x : toTop.obj X) : Prop :=
  ∃ K : SSet.{u}, K.Finite ∧ PathConnectedSpace (toTop.obj K) ∧
    ∃ (f : K ⟶ X) (k : toTop.obj K),
      Nonempty (Path (toTop.map f k) x) ∧
      Function.Bijective (FundamentalGroup.map (toTop.map f).hom k) ∧
      ∃ s : C(toTop.obj X, toTop.obj K),
        ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _)

private theorem of_finite_domination {K X : SSet.{u}} [K.Finite] [X.KanComplex]
    [PathConnectedSpace (toTop.obj K)] [PathConnectedSpace (toTop.obj X)]
    (x : toTop.obj X) (f : K ⟶ X) (a : toTop.obj K)
    [Group.FG (FundamentalGroup (toTop.obj K) a)]
    (sectionπ : FundamentalGroup (toTop.obj X) (toTop.map f a) →*
      FundamentalGroup (toTop.obj K) a)
    (hsectionπ : (FundamentalGroup.map (toTop.map f).hom a).comp sectionπ = MonoidHom.id _)
    (s : C(toTop.obj X, toTop.obj K))
    (hs : ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _)) :
    HasFinitePiOneSource X x := by
  classical
  let diskBasepoint := WallRelatorDisk.simplexBasepoint.{u}
  let diskBoundary := WallRelatorDisk.simplexBoundaryLoop.{u}
  let fπ := FundamentalGroup.map (toTop.map f).hom a
  obtain ⟨rels, hrels⟩ := exists_finset_ker_normalClosure_of_splitEpi fπ sectionπ hsectionπ
  have hdisk (j : rels) := WallRelatorDisk.exists_of_fundamentalGroupMap_eq_one f a j.val.val j.val.property
  choose disks hbase hboundary using hdisk
  let i := oldIn disks
  let g := extend disks
  let cells := actualDiskAttachment disks
  have hf : Function.Surjective fπ := by
    intro r
    exact ⟨sectionπ r, DFunLike.congr_fun hsectionπ r⟩
  have hfactor : i ≫ g = toTop.map f := oldIn_comp_extend disks
  have hgπ : Function.Bijective (FundamentalGroup.map g.hom (i a)) := by
    refine WallBoundary.fundamentalGroupMap_bijective_of_diskAttachment g cells (by decide) a (Subtype.val '' (rels : Set fπ.ker))
      ?_ ?_ ?_
    · rw [hfactor]
      exact hf
    · rw [hfactor]
      exact hrels.symm
    · rintro _ ⟨r, hr, rfl⟩
      let j : rels := ⟨r, hr⟩
      rw [← hboundary j]
      exact fundamentalGroupMap_oldIn_relator_eq_one disks j diskBasepoint diskBoundary (hbase j)
  have hjoined (a₁ a₂ : attachment disks) : Joined a₁ a₂ := by
    obtain ⟨b, hb⟩ := DiskAttachment.exists_joined_oldIn cells (by decide) a₁
    obtain ⟨c, hc⟩ := DiskAttachment.exists_joined_oldIn cells (by decide) a₂
    exact hb.symm.trans (((PathConnectedSpace.joined b c).map i.hom.continuous).trans hc)
  let cw := realizationCW K
  let : Finite cw.Cells := finite_realizationCWCells K
  have hOldModel := FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex cw
  obtain ⟨L, hL, e, l, hl, hπ⟩ :=
    exists_finite_originalKan_map_fundamentalGroup_transfer (model disks hOldModel) g
  let k := e.symm (i a)
  have hLconn : PathConnectedSpace (toTop.obj L) := by
    refine ⟨⟨k⟩, fun b c ↦ ?_⟩
    obtain ⟨H⟩ := e.left_inv
    exact (show Joined (e.symm (e b)) b from ⟨H.evalAt b⟩).symm.trans
      (((hjoined (e b) (e c)).map e.invFun.continuous).trans ⟨H.evalAt c⟩)
  refine ⟨L, hL, hLconn, l, k, PathConnectedSpace.joined _ _, (hπ (i a)).mpr hgπ, ?_⟩
  have hinv : ((toTop.map l).hom.comp e.invFun).Homotopic g.hom :=
    (hl.comp (.refl e.invFun)).trans (by
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl g.hom).comp e.right_inv)
  have hold : (g.hom.comp i.hom).Homotopic (toTop.map f).hom := by
    rw [← TopCat.hom_comp, hfactor]
  have hOld : ((toTop.map l).hom.comp (e.invFun.comp i.hom)).Homotopic (toTop.map f).hom := by
    rw [← ContinuousMap.comp_assoc]
    exact (hinv.comp (.refl i.hom)).trans hold
  refine ⟨(e.invFun.comp i.hom).comp s, ?_⟩
  rw [← ContinuousMap.comp_assoc]
  exact (hOld.comp (.refl s)).trans hs

/-- Finite domination and finite based generation give a finite source over the original
compact Kan target after attaching disks along a finite set of kernel relators. -/
theorem exists_finite_piOneSource_of_isCompactObject (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    [PathConnectedSpace (toTop.obj X.obj)] (x : toTop.obj X.obj) :
    HasFinitePiOneSource X.obj x := by
  obtain ⟨Y, hY, hconn, ⟨s, hs⟩, y, _, sectionπ, hsectionπ⟩ :=
    WallPiOneDomination.exists_finite_connected_subcomplex_homotopySection_and_split_fundamentalGroup
      X hX x
  let := X.property
  let := hY
  let := hconn
  let := fg_realizedFundamentalGroup (Y : SSet.{u}) y
  exact of_finite_domination x Y.ι (realizedVertex y) sectionπ hsectionπ s hs

/-- The finite source can be based at a vertex, where the actual simplicial map induces
a bijection on endomorphisms in the fundamental groupoid. The realized vertex image
is joined to the prescribed point of the target. -/
theorem exists_finite_simplicialPiOneSource_of_isCompactObject (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    [PathConnectedSpace (toTop.obj X.obj)] (x : toTop.obj X.obj) :
    ∃ K : SSet.{u}, K.Finite ∧ PathConnectedSpace (toTop.obj K) ∧
      ∃ (f : K ⟶ X.obj) (b : K _⦋0⦌),
        Nonempty (Path (toTop.map f (realizedVertex b)) x) ∧
        Function.Bijective ((SSet.mapFundamentalGroupoid f).mapEnd
          (SSet.FundamentalGroupoid.mk b)) ∧
        ∃ s : C(toTop.obj X.obj, toTop.obj K),
          ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _) := by
  obtain ⟨K, hK, hconn, f, k, ⟨q⟩, hf, s, hs⟩ :=
    exists_finite_piOneSource_of_isCompactObject X hX x
  obtain ⟨b, ⟨p⟩⟩ := WallPiOneDomination.exists_realizedVertex_path k
  refine ⟨K, hK, hconn, f, b, ⟨(p.map (toTop.map f).hom.continuous).trans q⟩, ?_, s, hs⟩
  exact (bijective_mapFundamentalGroupoid_mapEnd_iff_realized f b).2
    ((fundamentalGroup_map_bijective_iff_of_path (toTop.map f).hom p).2 hf)

end HigherToposTheory.WallPiOneAssembly

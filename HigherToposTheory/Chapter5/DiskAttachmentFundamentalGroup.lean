module

public import LeanFormalizations.Topology.DiskAttachmentConnectivity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Group.Subgroup.Ker
import all Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Fundamental group maps of disk attachments

In dimensions at least two, path compression in the actual attachment gives surjectivity
of the old inclusion on fundamental groups. Killing a normal generating family for the
kernel of a composite then gives an isomorphism for the extending map.
-/

public section

open CategoryTheory HomotopicalAlgebra TopCat

universe u v w

namespace HigherToposTheory.WallBoundary

/-- If a surjective intermediate map kills a set which normally generates the kernel of
a surjective composite, the second map in the factorization is bijective. -/
theorem bijective_of_normalClosure_ker_comp
    {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]
    (i : G →* H) (f : H →* K) (hi : Function.Surjective i)
    (hf : Function.Surjective (f.comp i)) (rels : Set G)
    (hker : (f.comp i).ker = Subgroup.normalClosure rels)
    (hrels : ∀ r ∈ rels, i r = 1) :
    Function.Bijective f := by
  have hle : (f.comp i).ker ≤ i.ker := by
    rw [hker]
    exact Subgroup.normalClosure_le_normal hrels
  refine ⟨(MonoidHom.ker_eq_bot_iff f).mp (le_antisymm ?_ bot_le), ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hi y
    exact hle (show x ∈ (f.comp i).ker from hy)
  · intro y
    obtain ⟨x, hx⟩ := hf y
    exact ⟨i x, hx⟩

/-- Attaching disks of dimension at least two gives a surjection on the based fundamental
group of the old space. -/
theorem fundamentalGroupMap_surjective_of_diskAttachment {Y Z : TopCat.{u}} {i : Y ⟶ Z}
    {d : ℕ} (cells : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell d) i)
    (hd : 2 ≤ d) (y : Y) :
    Function.Surjective (FundamentalGroup.map i.hom y) := by
  intro p
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  obtain ⟨δ, hδ⟩ := DiskAttachment.exists_path_homotopic_oldIn cells hd γ
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (δ.map i.hom.continuous) = p.toPath
  exact (Path.Homotopic.Quotient.eq.mpr hδ).trans hγ

private theorem fundamentalGroupMap_comp {Y Z X : TopCat.{u}}
    (i : Y ⟶ Z) (f : Z ⟶ X) (y : Y) :
    FundamentalGroup.map (i ≫ f).hom y =
      (FundamentalGroup.map f.hom (i y)).comp (FundamentalGroup.map i.hom y) := by
  apply MonoidHom.ext
  intro q
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
  have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q :=
    CategoryTheory.End.ext hγ
  rw [← hq]
  rfl

/-- Once the chosen kernel generators are killed, an extension across the actual disk
attachment induces an isomorphism on fundamental groups. -/
theorem fundamentalGroupMap_bijective_of_diskAttachment {Y Z X : TopCat.{u}}
    {i : Y ⟶ Z} (f : Z ⟶ X) {d : ℕ}
    (cells : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell d) i) (hd : 2 ≤ d)
    (y : Y) (rels : Set (FundamentalGroup Y y))
    (hf : Function.Surjective (FundamentalGroup.map (i ≫ f).hom y))
    (hker : (FundamentalGroup.map (i ≫ f).hom y).ker = Subgroup.normalClosure rels)
    (hrels : ∀ r ∈ rels, FundamentalGroup.map i.hom y r = 1) :
    Function.Bijective (FundamentalGroup.map f.hom (i y)) := by
  rw [fundamentalGroupMap_comp] at hf hker
  exact bijective_of_normalClosure_ker_comp _ _
    (fundamentalGroupMap_surjective_of_diskAttachment cells hd y) hf rels hker hrels

end HigherToposTheory.WallBoundary

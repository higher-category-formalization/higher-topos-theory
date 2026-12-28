module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalGeometry
public import LeanFormalizations.Topology.RelativeSingularHomotopy
public import Mathlib.Algebra.Category.Grp.Abelian

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalGeometry

/-!
# The singular pairs of the cubical stages

The preimage box and its intersection with the cubical boundary form a topological
pair. Its prefix contraction is a deformation retraction in the category of pairs.
The free slice has its full boundary, or is entirely in the stage boundary if a
controlled interval contains an endpoint.
-/

public noncomputable section

open CategoryTheory Set TopologicalSpace
open scoped unitInterval

namespace HigherToposTheory.DerivedProperBaseChange

open ProperBaseChangeCounterexample

/-- The actual compact cube and its boundary. -/
abbrev cubeSingularPair (d : ℕ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (UnitCube d)) (unitCubeBoundary d)

/-- The stage box with the boundary inherited from the ambient stage. -/
abbrev stageBoxPair {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (cubeOpenBox hm J))
    (Subtype.val ⁻¹' unitCubeBoundary (n + 1))

/-- The free-coordinate slice with the boundary inherited from the box. -/
abbrev stageSlicePair {m n : ℕ} (_hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (UnitCube (n + 1 - m)))
    {y | (∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set) ∨
      y ∈ unitCubeBoundary (n + 1 - m)}

private def subsetPairMap {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : C(X, Y)) (h : MapsTo f A B) :
    TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom
    ⟨fun x ↦ ⟨f x, h x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))

/-- Project the stage box onto the free coordinates. -/
def stageBoxToSlice {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    stageBoxPair hm J ⟶ stageSlicePair hm J := by
  refine subsetPairMap
    ⟨fun x ↦ (stageBoxSplit hm J x).2, (stageBoxSplit hm J).continuous.snd⟩ (fun x hx ↦ ?_)
  apply (stageBoxCollapse_mem_boundary hm J x).mp
  have h := (stageBoxDeformation hm J).prop 1 x hx
  change (x.val ∈ unitCubeBoundary (n + 1)) at hx
  change ((stageBoxDeformation hm J).toHomotopy (1, x)).val ∈ unitCubeBoundary (n + 1) at h
  rwa [(stageBoxDeformation hm J).toHomotopy.apply_one x] at h

/-- Insert the chosen prefix anchor to embed the free slice in the stage box. -/
def stageSliceToBox {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    stageSlicePair hm J ⟶ stageBoxPair hm J := by
  let e := stageBoxSplit hm J
  let s : C(UnitCube (n + 1 - m), cubeOpenBox hm J) :=
    ⟨fun y ↦ e.symm (prefixAnchor J, y), e.symm.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  refine subsetPairMap s (fun y hy ↦ ?_)
  have h := stageBoxCollapse_mem_boundary hm J (s y)
  have he : e (s y) = (prefixAnchor J, y) := e.apply_symm_apply _
  have hc : stageBoxCollapse hm J (s y) = s y := by
    unfold stageBoxCollapse
    change e.symm (prefixAnchor J, (e (s y)).2) = s y
    rw [he]
    rfl
  rw [hc] at h
  apply h.mpr
  change (∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set) ∨
    (e (s y)).2 ∈ unitCubeBoundary (n + 1 - m)
  rwa [he]

theorem stageSliceToBox_toSlice {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    stageSliceToBox hm J ≫ stageBoxToSlice hm J = 𝟙 (stageSlicePair hm J) := by
  have h (y : UnitCube (n + 1 - m)) :
      TopPair.Hom.fst (stageSliceToBox hm J ≫ stageBoxToSlice hm J) y = y :=
    congrArg Prod.snd ((stageBoxSplit hm J).apply_symm_apply (prefixAnchor J, y))
  exact MorphismProperty.Arrow.Hom.ext
    (TopCat.hom_ext (ContinuousMap.ext fun y ↦ Subtype.ext (h y.val)))
    (TopCat.hom_ext (ContinuousMap.ext h))

private theorem stageBoxPair_comp_fst {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) (x : cubeOpenBox hm J) :
    TopPair.Hom.fst (stageBoxToSlice hm J ≫ stageSliceToBox hm J) x =
      stageBoxCollapse hm J x := by
  unfold stageBoxCollapse
  rfl

/-- The checked linear deformation is a homotopy in the category of pairs. -/
def stageBoxPairHomotopy {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    TopPair.Homotopy (𝟙 (stageBoxPair hm J)) (stageBoxToSlice hm J ≫ stageSliceToBox hm J) where
  fst := (stageBoxDeformation hm J).toHomotopy.cast rfl
    (ContinuousMap.ext fun x ↦ (stageBoxPair_comp_fst hm J x).symm)
  snd := {
    toFun := fun p ↦ ⟨stageBoxDeformation hm J (p.1, p.2.val),
      (stageBoxDeformation hm J).prop p.1 p.2.val p.2.property⟩
    continuous_toFun := ((stageBoxDeformation hm J).toHomotopy.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext ((stageBoxDeformation hm J).toHomotopy.apply_zero y.val)
    map_one_left := fun y ↦ Subtype.ext
      (((stageBoxDeformation hm J).toHomotopy.apply_one y.val).trans
        (stageBoxPair_comp_fst hm J y.val).symm) }
  w := TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Projection identifies the singular homology of the actual stage box pair
with that of its free slice. -/
@[expose] def stageBoxSingularHomologyIso (R : AddCommGrpCat.{0}) {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) (k : ℕ) :
    (TopPair.toSSetPair.obj (stageBoxPair hm J)).homology R k ≅
      (TopPair.toSSetPair.obj (stageSlicePair hm J)).homology R k := by
  let F := TopPair.toSSetPair ⋙ SSetPair.homologyFunctor R k
  refine ⟨F.map (stageBoxToSlice hm J), F.map (stageSliceToBox hm J), ?_, ?_⟩
  · change F.map _ ≫ F.map _ = 𝟙 (F.obj (stageBoxPair hm J))
    rw [← F.map_comp, ← F.map_id]
    exact ((stageBoxPairHomotopy hm J).congr_singularHomologyMap R k).symm
  · change F.map _ ≫ F.map _ = 𝟙 (F.obj (stageSlicePair hm J))
    rw [← F.map_comp, stageSliceToBox_toSlice, F.map_id]

theorem stageBoxSingularHomologyIso_hom (R : AddCommGrpCat.{0}) {m n : ℕ}
    (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) (k : ℕ) :
    (stageBoxSingularHomologyIso R hm J k).hom =
      SSetPair.homologyMap (TopPair.toSSetPair.map (stageBoxToSlice hm J)) R k := rfl

end HigherToposTheory.DerivedProperBaseChange

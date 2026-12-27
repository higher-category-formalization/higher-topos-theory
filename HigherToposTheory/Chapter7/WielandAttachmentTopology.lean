module

public import HigherToposTheory.Chapter1.AttachmentHomotopyInvariance
public import HigherToposTheory.Chapter1.SphereExtendsToBall
public import HigherToposTheory.Chapter1.WeakHomotopySphere
public import HigherToposTheory.Chapter1.CompactlyGeneratedWeakHausdorff
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-! # Point-set topology of a sphere attachment

For the Moore-space coefficient in [HTT Warning 7.2.2.31, p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
attach a closed three-ball to a two-sphere by any continuous boundary map.
The bottom sphere is a closed subspace and its complement is the open cell.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Metric Set Topology
open scoped unitInterval

namespace HigherToposTheory.SphereAttachment

noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := EuclideanSphere 2
abbrev Disk := closedBall (0 : Ambient) 1
abbrev Interior := ball (0 : Ambient) 1
abbrev space (d : C(Sphere, Sphere)) := AttachmentHomotopy.PO (SphereExtendsToBall.sphereInclusion 2) d
abbrev bottom (d : C(Sphere, Sphere)) := AttachmentHomotopy.left (SphereExtendsToBall.sphereInclusion 2) d
abbrev cell (d : C(Sphere, Sphere)) := AttachmentHomotopy.right (SphereExtendsToBall.sphereInclusion 2) d

variable (d : C(Sphere, Sphere))

private abbrev incl := SphereExtendsToBall.sphereInclusion 2
abbrev intoDisk : C(Interior, Disk) :=
  ⟨fun x ↦ ⟨x.val, ball_subset_closedBall x.property⟩, by fun_prop⟩

/-- Parametrization of the open three-cell by the interior of the actual disk. -/
abbrev openCell : C(Interior, space d) := (cell d).comp intoDisk

private theorem bottom_or_cell (w : space d) :
    (∃ s, bottom d s = w) ∨ ∃ b, cell d b = w :=
  Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout (TopCat.ofHom d)
    (TopCat.ofHom incl)).map (forget TopCat)) w

private theorem openBall_or_boundary (b : Disk) :
    (∃ t, intoDisk t = b) ∨ ∃ s, incl s = b := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp b.property) with h | h
  · exact Or.inl ⟨⟨b.val, mem_ball_zero_iff.mpr h⟩, rfl⟩
  · exact Or.inr ⟨⟨b.val, mem_sphere_zero_iff_norm.mpr h⟩, Subtype.ext (SphereExtendsToBall.sphereInclusion_val 2 _)⟩

/-- Every point has a representative on the bottom or in the open cell. -/
theorem bottom_or_openCell (w : space d) :
    (∃ s, bottom d s = w) ∨ ∃ t, openCell d t = w := by
  rcases bottom_or_cell d w with h | ⟨b, rfl⟩
  · exact Or.inl h
  rcases openBall_or_boundary b with ⟨t, rfl⟩ | ⟨s, rfl⟩
  · exact Or.inr ⟨t, rfl⟩
  · exact Or.inl ⟨d s, AttachmentHomotopy.seam incl d s⟩

/-- Height vanishes on the bottom sphere and is positive on the open cell. -/
def height : C(space d, ℝ) :=
  AttachmentHomotopy.glue (ContinuousMap.const _ 0)
    (⟨fun b : Disk ↦ 1 - ‖b.val‖, by fun_prop⟩ : C(Disk, ℝ)) (by
      intro s
      change 0 = 1 - ‖(SphereExtendsToBall.sphereInclusion 2 s).val‖
      rw [SphereExtendsToBall.sphereInclusion_val]
      rw [mem_sphere_zero_iff_norm.mp s.property, sub_self])

theorem height_bottom (s : Sphere) : height d (bottom d s) = 0 :=
  AttachmentHomotopy.glue_l _ _ _ _

theorem height_cell (b : Disk) : height d (cell d b) = 1 - ‖b.val‖ :=
  AttachmentHomotopy.glue_r _ _ _ _

theorem height_openCell_pos (t : Interior) : 0 < height d (openCell d t) := by
  rw [show openCell d t = cell d (intoDisk t) from rfl, height_cell]
  exact sub_pos.mpr (mem_ball_zero_iff.mp t.property)

/-- Weighted disk coordinates vanish on the boundary but distinguish
interior points of the same positive height. -/
def weighted : C(space d, Ambient) :=
  AttachmentHomotopy.glue (ContinuousMap.const _ 0)
    (⟨fun b : Disk ↦ (1 - ‖b.val‖) • b.val, by fun_prop⟩ : C(Disk, Ambient)) (by
      intro s
      change 0 = (1 - ‖(SphereExtendsToBall.sphereInclusion 2 s).val‖) • (SphereExtendsToBall.sphereInclusion 2 s).val
      rw [SphereExtendsToBall.sphereInclusion_val]
      rw [mem_sphere_zero_iff_norm.mp s.property, sub_self, zero_smul])

theorem weighted_cell (b : Disk) : weighted d (cell d b) = (1 - ‖b.val‖) • b.val :=
  AttachmentHomotopy.glue_r _ _ _ _

theorem recover_openCell (t : Interior) :
    (height d (openCell d t))⁻¹ • weighted d (openCell d t) = t.val := by
  have hn := (height_openCell_pos d t).ne'
  change height d (cell d (intoDisk t)) ≠ 0 at hn
  rw [height_cell] at hn
  change (height d (cell d (intoDisk t)))⁻¹ • weighted d (cell d (intoDisk t)) = t.val
  rw [height_cell, weighted_cell, inv_smul_smul₀ hn]
  rfl

/-- The first ambient coordinate extends the inclusion of the bottom sphere.
Only the vector-space valued boundary map has to extend over the disk. -/
private theorem exists_bottom_coordinate :
    ∃ e : C(space d, Ambient), ∀ s : Sphere, e (bottom d s) = s.val := by
  let l : C(Sphere, Ambient) := ⟨Subtype.val, continuous_subtype_val⟩
  have h : (l.comp d).Homotopic (ContinuousMap.const _ 0) := by
    refine ⟨{ toFun := fun t ↦ (1 - (t.1 : ℝ)) • l (d t.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun _ ↦ by simp [l]
              map_one_left := fun _ ↦ by simp }⟩
  obtain ⟨r, hr⟩ := (SphereExtendsToBall.homotopic_const_iff_exists_extension 2 _).1 ⟨_, h⟩
  let hglue : ∀ a : Sphere, l (d a) = r (incl a) := fun a ↦ (DFunLike.congr_fun hr a).symm
  exact ⟨AttachmentHomotopy.glue l r hglue, fun s ↦ AttachmentHomotopy.glue_l l r hglue s⟩

instance : CompactSpace (space d) := by
  have hu : range (bottom d) ∪ range (cell d) = univ := eq_univ_of_forall (bottom_or_cell d)
  exact isCompact_univ_iff.mp (hu ▸ (isCompact_range (bottom d).continuous).union (isCompact_range (cell d).continuous))

instance : T2Space (space d) := by
  obtain ⟨e, he⟩ := exists_bottom_coordinate d
  let F := e.prodMk ((height d).prodMk (weighted d))
  apply T2Space.of_injective_continuous (f := F) _ F.continuous
  intro a b hab
  have hh := congrArg (fun t : Ambient × ℝ × Ambient ↦ t.2.1) hab
  change height d a = height d b at hh
  rcases bottom_or_openCell d a with ⟨s, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases bottom_or_openCell d b with ⟨s', rfl⟩ | ⟨t', rfl⟩
  · apply congrArg (bottom d)
    exact Subtype.ext ((he s).symm.trans ((congrArg Prod.fst hab).trans (he s')))
  · rw [height_bottom] at hh
    exact ((height_openCell_pos d t').ne hh).elim
  · rw [height_bottom] at hh
    exact ((height_openCell_pos d t).ne' hh).elim
  · have hcoord := congrArg (fun q : Ambient × ℝ × Ambient ↦ q.2.1⁻¹ • q.2.2) hab
    apply congrArg (openCell d)
    exact Subtype.ext ((recover_openCell d t).symm.trans (hcoord.trans (recover_openCell d t')))

/-- The old sphere retains its topology and is closed in the attachment. -/
theorem isClosedEmbedding_bottom : IsClosedEmbedding (bottom d) := by
  obtain ⟨e, he⟩ := exists_bottom_coordinate d
  exact (bottom d).continuous.isClosedEmbedding (fun a b h ↦
    Subtype.ext ((he a).symm.trans ((congrArg e h).trans (he b))))

theorem range_openCell : range (openCell d) = (range (bottom d))ᶜ := by
  ext w
  constructor
  · rintro ⟨t, rfl⟩ ⟨s, hs⟩
    have h := height_openCell_pos d t
    rw [← hs, height_bottom] at h
    exact (lt_irrefl _ h)
  · intro hw
    exact (bottom_or_openCell d w).resolve_left hw

/-- The complement of the bottom sphere has the coordinates of the open ball. -/
def openCellHomeomorph : Interior ≃ₜ ↥((range (bottom d))ᶜ) := by
  let A : Set (space d) := (range (bottom d))ᶜ
  let inv (w : A) : Interior := ⟨(height d w.val)⁻¹ • weighted d w.val, by
    obtain ⟨t, ht⟩ := (range_openCell d ▸ w.property : w.val ∈ range (openCell d))
    rw [← ht, recover_openCell]
    exact t.property⟩
  refine { toFun := fun t ↦ ⟨openCell d t, range_openCell d ▸ mem_range_self t⟩
           invFun := inv
           left_inv := fun t ↦ Subtype.ext (recover_openCell d t)
           right_inv := ?_
           continuous_toFun := (openCell d).continuous.subtype_mk _
           continuous_invFun := ?_ }
  · rintro ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := (range_openCell d ▸ hw : w ∈ range (openCell d))
    exact Subtype.ext (congrArg (openCell d) (Subtype.ext (recover_openCell d t)))
  · apply Continuous.subtype_mk
    have hn (w : A) : height d w.val ≠ 0 := by
      obtain ⟨t, ht⟩ := (range_openCell d ▸ w.property : w.val ∈ range (openCell d))
      exact ht ▸ (height_openCell_pos d t).ne'
    exact (((height d).continuous.comp continuous_subtype_val).inv₀ hn).smul
      ((weighted d).continuous.comp continuous_subtype_val)

/-- The homeomorphism's forward map is the restriction of the characteristic map. -/
@[simp] theorem openCellHomeomorph_val (t : Interior) : ((openCellHomeomorph d) t).val = openCell d t := rfl

theorem isOpenEmbedding_openCell : IsOpenEmbedding (openCell d) :=
  (isClosedEmbedding_bottom d).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (openCellHomeomorph d).isOpenEmbedding

instance : PathConnectedSpace (space d) := by
  let q : Sphere := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let : PathConnectedSpace Sphere := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [finrank_euclideanSpace_fin]; decide)) (0 : Ambient) zero_le_one)
  let : PathConnectedSpace Disk := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : Ambient) 1).isPathConnected ⟨0, by simp⟩)
  have hj (w : space d) : Joined (bottom d (d q)) w := by
    rcases bottom_or_cell d w with ⟨s, rfl⟩ | ⟨b, rfl⟩
    · exact (PathConnectedSpace.joined _ s).map (bottom d).continuous
    · rw [AttachmentHomotopy.seam incl d q]
      exact (PathConnectedSpace.joined _ b).map (cell d).continuous
  exact ⟨⟨bottom d (d q)⟩, fun a b ↦ (hj a).symm.trans (hj b)⟩

/-- The small compactly generated weak Hausdorff coefficient with the pushout topology. -/
def coefficient : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (space d), isWeakHausdorff_of_t2 _⟩

instance : CompactSpace (coefficient d).obj :=
  inferInstanceAs (CompactSpace (space d))

instance : T2Space (coefficient d).obj :=
  inferInstanceAs (T2Space (space d))

instance : PathConnectedSpace (coefficient d).obj :=
  inferInstanceAs (PathConnectedSpace (space d))

end
end HigherToposTheory.SphereAttachment

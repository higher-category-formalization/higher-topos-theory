module

public import HigherToposTheory.Chapter7.WielandAttachmentTopology
public import Mathlib.Topology.CWComplex.Classical.Finite
public import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
public import HigherToposTheory.Chapter1.ClassicalCWAttachments
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! # A three-cell CW structure on the sphere attachment

For the Moore-space coefficient of [HTT Warning 7.2.2.31, printed p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the two-sphere is the one-point compactification of an open two-cell. Attach
a three-disk along its specified boundary map, using the actual closed disk
map and the open-cell chart of the topological pushout. -/

public section

open CategoryTheory Set Metric Topology
open HigherToposTheory.SphereAttachment

namespace HigherToposTheory.SphereAttachmentCW

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev O (n : ℕ) := ball (0 : V n) 1
private abbrev D (n : ℕ) := closedBall (0 : V n) 1

/-- Continuous data on the closed classical disk, with an embedded interior. -/
private structure Chart (n : ℕ) (X : Type) [TopologicalSpace X] where
  map : V n → X
  cont : ContinuousOn map (D n)
  emb : IsEmbedding (fun a : O n ↦ map a.val)

private def Chart.pe {n : ℕ} {X : Type} [TopologicalSpace X] (c : Chart n X) : PartialEquiv (V n) X :=
  Set.InjOn.toPartialEquiv c.map (O n) (fun a ha b hb h ↦
    congrArg Subtype.val (c.emb.injective (show c.map (⟨a, ha⟩ : O n).val = c.map (⟨b, hb⟩ : O n).val from h)))

private theorem Chart.contInv {n : ℕ} {X : Type} [TopologicalSpace X] (c : Chart n X) :
    ContinuousOn c.pe.symm c.pe.target := by
  let inv (z : c.pe.target) : O n := ⟨c.pe.symm z.val, c.pe.map_target z.property⟩
  have hinv : Continuous inv := c.emb.continuous_iff.mpr (by
    convert continuous_subtype_val (p := fun z ↦ z ∈ c.pe.target) using 1
    ext z
    exact c.pe.right_inv z.property)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hinv)

private def collapse (n : ℕ) (t : V n) : OnePoint (O n) := by
  classical
  exact if h : t ∈ O n then (⟨t,h⟩ : O n) else OnePoint.infty

private theorem continuous_collapse (n : ℕ) : Continuous (collapse n) := by
  classical
  apply continuous_def.mpr
  intro s hs
  have preimage {a : Set (OnePoint (O n))} (ha : OnePoint.infty ∉ a) :
      collapse n ⁻¹' a = Subtype.val '' (OnePoint.some ⁻¹' a : Set (O n)) := by
    ext t
    by_cases ht : t ∈ O n
    · constructor
      · intro h
        exact ⟨⟨t, ht⟩, by simpa [collapse, ht] using h, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        simpa [collapse, v.property] using hv
    · have hi : t ∉ Subtype.val '' (OnePoint.some ⁻¹' a : Set (O n)) := by
        rintro ⟨v, _, rfl⟩
        exact ht v.property
      simp [collapse, ht, ha, hi]
  by_cases hinf : OnePoint.infty ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl, preimage (by simpa using hinf)]
    exact (((OnePoint.isOpen_iff_of_mem' hinf).mp hs).1.image continuous_subtype_val).isClosed
  · rw [preimage hinf]
    exact isOpen_ball.isOpenMap_subtype_val _ ((OnePoint.isOpen_iff_of_notMem hinf).mp hs)

private def sphereHomeo : OnePoint (O 2) ≃ₜ Sphere :=
  (Homeomorph.unitBall (E := V 2)).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (by simp [V]))

/-- The omitted point of the stereographic chart is the zero-cell. -/
def pole : Sphere := sphereHomeo OnePoint.infty

variable (d : C(Sphere, Sphere))

private def zeroChart : Chart 0 (space d) where
  map := fun _ ↦ bottom d pole
  cont := continuousOn_const
  emb := IsEmbedding.of_subsingleton _

private def twoChar (t : V 2) : space d := bottom d (sphereHomeo (collapse 2 t))

private theorem twoChar_interior (a : O 2) :
    twoChar d a.val = bottom d (sphereHomeo (OnePoint.some a)) := by
  simp [twoChar, collapse, a.property]

private def twoChart : Chart 2 (space d) where
  map := twoChar d
  cont := ((bottom d).continuous.comp (sphereHomeo.continuous.comp (continuous_collapse 2))).continuousOn
  emb := by
    have h : (fun a : O 2 ↦ twoChar d a.val) = (bottom d) ∘ sphereHomeo ∘ OnePoint.some :=
      funext (twoChar_interior d)
    rw [h]
    exact (isClosedEmbedding_bottom d).isEmbedding.comp
      (sphereHomeo.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding)

private def openThree : O 3 ≃ₜ Interior :=
  (((classicalCWDiskChart 3).image Interior).trans
    (Homeomorph.setCongr (classicalCWDiskChart_image_ball 3))).symm

private def closedThree : D 3 ≃ₜ Disk :=
  (((classicalCWDiskChart 3).image Disk).trans
    (Homeomorph.setCongr (classicalCWDiskChart_image_closedBall 3))).symm

private def threeChar (t : V 3) : space d := by
  classical
  exact if h : t ∈ D 3 then cell d (closedThree ⟨t,h⟩) else bottom d pole

private theorem threeChar_closed (t : D 3) : threeChar d t.val = cell d (closedThree t) := by
  simp [threeChar, t.property]

private theorem threeChar_interior (t : O 3) : threeChar d t.val = openCell d (openThree t) :=
  threeChar_closed d ⟨t.val, ball_subset_closedBall t.property⟩

private def threeChart : Chart 3 (space d) where
  map := threeChar d
  cont := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((cell d).continuous.comp closedThree.continuous).congr (fun t ↦ (threeChar_closed d t).symm)
  emb := by
    rw [show (fun a : O 3 ↦ threeChar d a.val) = (openCell d) ∘ openThree from funext (threeChar_interior d)]
    exact (isOpenEmbedding_openCell d).isEmbedding.comp openThree.isEmbedding

private theorem two_boundary {t : V 2} (ht : t ∈ sphere 0 1) :
    twoChar d t = bottom d pole := by
  have h : t ∉ O 2 := fun ho ↦ (mem_ball_zero_iff.mp ho).ne (mem_sphere_zero_iff_norm.mp ht)
  simp [twoChar, collapse, h, pole]

private theorem two_ne_zero (a : O 2) : twoChar d a.val ≠ bottom d pole := by
  rw [twoChar_interior]
  intro h
  exact (OnePoint.coe_ne_infty a) (sphereHomeo.injective ((isClosedEmbedding_bottom d).injective h))

private theorem two_image_closed : twoChar d '' D 2 = range (bottom d) := by
  classical
  ext w
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨a, rfl⟩ := sphereHomeo.surjective s
    induction a using OnePoint.rec with
    | infty =>
      let t : V 2 := fun _ ↦ 1
      have ht : t ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr (by simp [t, pi_norm_const])
      exact ⟨t, sphere_subset_closedBall ht, two_boundary d ht⟩
    | coe a =>
      exact ⟨a.val, ball_subset_closedBall a.property, twoChar_interior d a⟩

private theorem three_image_open : threeChar d '' O 3 = (range (bottom d))ᶜ := by
  rw [← range_openCell d]
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (threeChar_interior d ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := openThree.surjective t
    exact ⟨a.val, a.property, threeChar_interior d a⟩

private theorem three_boundary {t : V 3} (ht : t ∈ sphere 0 1) :
    threeChar d t ∈ range (bottom d) := by
  obtain ⟨b, hb, rfl⟩ := (classicalCWDiskChart_image_sphere 3 ▸ ht :
    t ∈ classicalCWDiskChart 3 '' sphere 0 1)
  let a : Sphere := ⟨b, hb⟩
  have h : classicalCWDiskChart 3 b ∈ D 3 := sphere_subset_closedBall ht
  rw [show threeChar d (classicalCWDiskChart 3 b) = _ from threeChar_closed d ⟨_, h⟩]
  refine ⟨d a, (AttachmentHomotopy.seam (SphereExtendsToBall.sphereInclusion 2) d a).trans ?_⟩
  apply congrArg (cell d)
  apply Subtype.ext
  exact (SphereExtendsToBall.sphereInclusion_val _ a).trans
    ((classicalCWDiskChart 3).symm_apply_apply b).symm

/-- The cells are indexed by their actual dimensions. -/
inductive Cell : ℕ → Type
  | point : Cell 0
  | face : Cell 2
  | solid : Cell 3

private def chart : (n : ℕ) → Cell n → Chart n (space d)
  | _, .point => zeroChart d
  | _, .face => twoChart d
  | _, .solid => threeChart d

private instance (n : ℕ) : Subsingleton (Cell n) := ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

private theorem bounded : ∀ᶠ n in Filter.atTop, IsEmpty (Cell n) := by
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  exact ⟨fun a ↦ by cases a <;> omega⟩

private theorem three_not_bottom {t : V 3} (ht : t ∈ O 3) :
    threeChar d t ∉ range (bottom d) := by
  change threeChar d t ∈ (range (bottom d))ᶜ
  rw [← three_image_open]
  exact ⟨t, ht, rfl⟩

/-- Dimension of the unique open stratum containing a point. -/
private def dimension (w : space d) : ℕ := by
  classical
  exact if w = bottom d pole then 0 else if w ∈ range (bottom d) then 2 else 3

private theorem dim_on_open {n : ℕ} (i : Cell n) (a : O n) :
    dimension d ((chart d n i).map a.val) = n := by
  classical
  cases i with
  | point => simp [chart, zeroChart, dimension]
  | face =>
    change dimension d (twoChar d a.val) = 2
    simp [dimension, two_ne_zero d a, show twoChar d a.val ∈ range (bottom d) from ⟨_, rfl⟩]
  | solid =>
    change dimension d (threeChar d a.val) = 3
    have h := three_not_bottom d a.property
    simp [dimension, h, show threeChar d a.val ≠ bottom d pole from fun he ↦ h ⟨_, he.symm⟩]

private theorem disjoint_cells :
    (univ : Set (Σ n, Cell n)).PairwiseDisjoint (fun i ↦ (chart d i.1 i.2).pe '' O i.1) := by
  rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
  apply disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  have hn : m = n := (dim_on_open d j ⟨b, hb⟩).symm.trans
    ((congrArg (dimension d) he).trans (dim_on_open d i ⟨a, ha⟩))
  subst m
  exact hne (congrArg (Sigma.mk n) (Subsingleton.elim i j))

private theorem maps_boundary {n : ℕ} (i : Cell n) : MapsTo (chart d n i).pe (sphere 0 1)
    (⋃ (m < n) (j : Cell m), (chart d m j).pe '' D m) := by
  intro t ht
  cases i with
  | point =>
    have hg := mem_sphere_zero_iff_norm.mp ht
    rw [Subsingleton.elim t 0, norm_zero] at hg
    exact (zero_ne_one hg).elim
  | face =>
    refine mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨by decide, mem_iUnion.2 ⟨Cell.point, ?_⟩⟩⟩
    exact ⟨0, mem_closedBall_self zero_le_one, (two_boundary d ht).symm⟩
  | solid =>
    refine mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨by decide, mem_iUnion.2 ⟨Cell.face, ?_⟩⟩⟩
    exact (two_image_closed d).symm ▸ three_boundary d ht

private theorem covers :
    (⋃ (n : ℕ) (i : Cell n), (chart d n i).pe '' D n) = univ := by
  apply eq_univ_of_forall
  intro w
  rcases bottom_or_openCell d w with h | ⟨t, rfl⟩
  · exact mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨Cell.face, (two_image_closed d).symm ▸ h⟩⟩
  · obtain ⟨a, rfl⟩ := openThree.surjective t
    exact mem_iUnion.2 ⟨3, mem_iUnion.2 ⟨Cell.solid, a.val, ball_subset_closedBall a.property,
      threeChar_interior d a⟩⟩

/-- The classical finite cell presentation on the actual underlying pushout. -/
@[instance_reducible] def structureOn : CWComplex (univ : Set (space d)) :=
  CWComplex.mkFinite _ Cell (fun n i ↦ (chart d n i).pe) bounded (fun _ ↦ inferInstance)
    (fun _ _ ↦ rfl) (fun n i ↦ (chart d n i).cont) (fun n i ↦ (chart d n i).contInv)
    (disjoint_cells d) (fun _ i ↦ maps_boundary d i) (covers d)

theorem finite_structureOn : letI := structureOn d; CWComplex.Finite (univ : Set (space d)) := by
  apply CWComplex.finite_mkFinite

/-- The named point, face and solid index the actual Mathlib cells. -/
def indexEquiv (n : ℕ) : Cell n ≃ (structureOn d).cell n := Equiv.refl _

theorem cell_nonempty_iff (n : ℕ) :
    Nonempty ((structureOn d).cell n) ↔ n = 0 ∨ n = 2 ∨ n = 3 := by
  constructor
  · rintro ⟨i⟩
    cases (indexEquiv d n).symm i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨indexEquiv d 0 .point⟩
    · exact ⟨indexEquiv d 2 .face⟩
    · exact ⟨indexEquiv d 3 .solid⟩

theorem subsingleton_cells (n : ℕ) : Subsingleton ((structureOn d).cell n) :=
  (indexEquiv d n).symm.injective.subsingleton

/-- The unique zero-cell is the chosen point on the bottom sphere. -/
theorem open_point : letI := structureOn d
    RelCWComplex.openCell (C := (univ : Set (space d))) 0 (indexEquiv d 0 .point) = {bottom d pole} := by
  change (fun _ : V 0 ↦ bottom d pole) '' O 0 = _
  exact Set.Nonempty.image_const (nonempty_ball.mpr zero_lt_one) _

theorem open_face : letI := structureOn d
    RelCWComplex.openCell (C := (univ : Set (space d))) 2 (indexEquiv d 2 .face) =
      range (bottom d) \ {bottom d pole} := by
  change twoChar d '' O 2 = _
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨_, rfl⟩, two_ne_zero d ⟨t, ht⟩⟩
  · rintro ⟨⟨s, rfl⟩, hn⟩
    obtain ⟨a, rfl⟩ := sphereHomeo.surjective s
    induction a using OnePoint.rec with
    | infty => exact (hn rfl).elim
    | coe t => exact ⟨t.val, t.property, twoChar_interior d t⟩

theorem face_apply_boundary {t : Fin 2 → ℝ} (ht : t ∈ sphere 0 1) :
    (structureOn d).map 2 (indexEquiv d 2 .face) t = bottom d pole :=
  two_boundary d ht

theorem closed_face : letI := structureOn d
    RelCWComplex.closedCell (C := (univ : Set (space d))) 2 (indexEquiv d 2 .face) = range (bottom d) :=
  two_image_closed d

theorem open_solid : letI := structureOn d
    RelCWComplex.openCell (C := (univ : Set (space d))) 3 (indexEquiv d 3 .solid) = (range (bottom d))ᶜ :=
  three_image_open d

/-- On the entire closed disk, after the Euclidean-to-classical change of
coordinates, the characteristic map is the original pushout map. -/
theorem solid_apply_disk (b : Disk) :
    (structureOn d).map 3 (indexEquiv d 3 .solid) (classicalCWDiskChart 3 b.val) = cell d b :=
  (threeChar_closed d (closedThree.symm b)).trans (congrArg (cell d) (closedThree.apply_symm_apply b))

theorem solid_apply_interior (b : Interior) :
    (structureOn d).map 3 (indexEquiv d 3 .solid) (classicalCWDiskChart 3 b.val) = openCell d b :=
  solid_apply_disk d (intoDisk b)

theorem solid_apply_boundary (s : Sphere) :
    (structureOn d).map 3 (indexEquiv d 3 .solid) (classicalCWDiskChart 3 s.val) = bottom d (d s) := by
  rw [← SphereExtendsToBall.sphereInclusion_val 2 s, solid_apply_disk]
  exact (AttachmentHomotopy.seam _ _ s).symm

/-- The singular complex of this coefficient admits a geometric weak
equivalence from a finite simplicial set. -/
theorem exists_finite_singular_model :
    ∃ K : SSet.{0}, K.Finite ∧ ∃ f : K ⟶ TopCat.toSSet.obj (TopCat.of (coefficient d).obj),
      simplicialGeometricWeakEquivalences f := by
  let := structureOn d
  let := finite_structureOn d
  exact FiniteCWSimplicialModels.exists_finite_geometricWeakEquivalence_toSSet_of_classicalCW (space d)

end
end HigherToposTheory.SphereAttachmentCW

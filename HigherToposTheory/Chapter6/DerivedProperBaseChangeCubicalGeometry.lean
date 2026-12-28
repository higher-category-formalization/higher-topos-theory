module

public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Homotopy.Product

import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite cubical pairs in the unbounded proper base-change witness

The abelian witness for HTT Remark 6.5.4.3 uses the stages
`I^(n+1) → Q × I` with tail coordinates `1/2` and height `1/(n+2)`.
We reuse the projection, fibre, and basic intervals of the hypercomplete
counterexample. The stage index starts at zero, so the paper's dimension is `n+1`.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open scoped unitInterval

namespace HigherToposTheory.DerivedProperBaseChange

open ProperBaseChangeCounterexample

private theorem exists_starConvex_ball_inter_iUnion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]
    (F : ι → Set E) (hclosed : ∀ i, IsClosed (F i)) (hconvex : ∀ i, Convex ℝ (F i))
    (x : E) :
    ∃ δ > 0, ∀ r, 0 < r → r ≤ δ → StarConvex ℝ x (Metric.ball x r ∩ ⋃ i, F i) := by
  let D := ⋃ i : {i // x ∉ F i}, F i.val
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i ↦ hclosed i.val
  have hxD : x ∈ Dᶜ := fun hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact i.property hi
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hD.isOpen_compl.mem_nhds hxD)
  refine ⟨δ, hδ, fun r hr hrδ y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy.2
  have hxi : x ∈ F i := by
    by_contra hi
    exact hball (Metric.ball_subset_ball hrδ hy.1) (mem_iUnion.mpr ⟨⟨i, hi⟩, hyi⟩)
  exact ⟨convex_ball x r (Metric.mem_ball_self hr) hy.1 ha hb hab,
    mem_iUnion.mpr ⟨i, hconvex i hxi hyi ha hb hab⟩⟩

private theorem stronglyLocallyContractibleSpace_of_starConvexBalls
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : IsEmbedding f)
    (h : ∀ x, ∃ δ > 0, ∀ r, 0 < r → r ≤ δ →
      StarConvex ℝ (f x) (Metric.ball (f x) r ∩ range f)) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨δ, hδ, hstar⟩ := h x
    obtain ⟨r, hr, hsub⟩ := (hf.basis_nhds Metric.nhds_basis_ball).mem_iff.mp hU
    let V := Metric.ball (f x) (min r δ)
    have hpos : 0 < min r δ := lt_min hr hδ
    have e := hf.homeomorphOfSubsetRange (s := V ∩ range f) inter_subset_right
    have hpre : f ⁻¹' (V ∩ range f) = f ⁻¹' V := by ext z; simp [V]
    refine ⟨f ⁻¹' V, hf.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hpos),
      ?_, fun y hy ↦ hsub (Metric.ball_subset_ball (min_le_left _ _) hy)⟩
    rw [← hpre]
    exact e.contractibleSpace_iff.mpr ((hstar _ hpos (min_le_right _ _)).contractibleSpace
      ⟨f x, Metric.mem_ball_self hpos, mem_range_self x⟩)

private abbrev realCubeCoordinates {m : ℕ} (x : UnitCube m) : Fin m → ℝ :=
  fun i ↦ (x i : ℝ)

private theorem isEmbedding_realCubeCoordinates (m : ℕ) :
    IsEmbedding (realCubeCoordinates (m := m)) :=
  IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal

private theorem range_realCubeCoordinates (m : ℕ) :
    range (realCubeCoordinates (m := m)) = pi univ (fun _ ↦ Icc (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_pi.mpr fun i _ ↦ (y i).property
  · intro hx
    exact ⟨fun i ↦ ⟨x i, mem_pi.mp hx i (mem_univ i)⟩, rfl⟩

/-- Sup-metric boxes intersect the unit cube in convex, contractible neighborhoods. -/
instance unitCubeStronglyLocallyContractible (m : ℕ) :
    StronglyLocallyContractibleSpace (UnitCube m) := by
  apply stronglyLocallyContractibleSpace_of_starConvexBalls (isEmbedding_realCubeCoordinates m)
  intro x
  refine ⟨1, one_pos, fun r hr _ ↦ ?_⟩
  have hc : Convex ℝ (range (realCubeCoordinates (m := m))) := by
    rw [range_realCubeCoordinates]
    exact convex_pi fun _ _ ↦ convex_Icc _ _
  exact ((convex_ball _ _).inter hc).starConvex ⟨Metric.mem_ball_self hr, mem_range_self x⟩

private abbrev realCubeBoundaryCoordinates {m : ℕ} (x : unitCubeBoundary m) : Fin m → ℝ :=
  realCubeCoordinates x.val

private def realCubeFace (m : ℕ) (i : Fin m × Bool) : Set (Fin m → ℝ) :=
  pi univ (fun _ ↦ Icc (0 : ℝ) 1) ∩ {x | x i.1 = if i.2 then 1 else 0}

private theorem range_realCubeBoundaryCoordinates (m : ℕ) :
    range (realCubeBoundaryCoordinates (m := m)) = ⋃ i, realCubeFace m i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hy := y.property
    change ∃ i, y.val i = 0 ∨ y.val i = 1 at hy
    obtain ⟨i, hi | hi⟩ := hy
    · exact mem_iUnion.mpr ⟨(i, false), mem_pi.mpr fun j _ ↦ (y.val j).property,
        congrArg Subtype.val hi⟩
    · exact mem_iUnion.mpr ⟨(i, true), mem_pi.mpr fun j _ ↦ (y.val j).property,
        congrArg Subtype.val hi⟩
  · intro hx
    obtain ⟨⟨i, endpoint⟩, hxCube, hi⟩ := mem_iUnion.mp hx
    let y : UnitCube m := fun j ↦ ⟨x j, mem_pi.mp hxCube j (mem_univ j)⟩
    refine ⟨⟨y, ⟨i, ?_⟩⟩, rfl⟩
    cases endpoint
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)

/-- Small sup-metric coordinate boxes on the cubical boundary are star convex about their
center. Each point in the box shares an incident face with the center. -/
theorem exists_starConvex_unitCubeBoundary_ball {m : ℕ} (x : unitCubeBoundary m) :
    ∃ δ > 0, ∀ r, 0 < r → r ≤ δ →
      StarConvex ℝ (fun i ↦ (x.val i : ℝ))
        (Metric.ball (fun i ↦ (x.val i : ℝ)) r ∩
          range (fun y : unitCubeBoundary m ↦ fun i ↦ (y.val i : ℝ))) := by
  change ∃ δ > 0, ∀ r, 0 < r → r ≤ δ →
    StarConvex ℝ (realCubeBoundaryCoordinates x)
      (Metric.ball (realCubeBoundaryCoordinates x) r ∩ range realCubeBoundaryCoordinates)
  rw [range_realCubeBoundaryCoordinates]
  apply exists_starConvex_ball_inter_iUnion
  · exact fun i ↦ (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter
      (isClosed_eq (continuous_apply i.1) continuous_const)
  · intro i
    refine (convex_pi fun _ _ ↦ convex_Icc _ _).inter ?_
    intro y hy z hz a b ha hb hab
    change y i.1 = _ at hy
    change z i.1 = _ at hz
    change a * y i.1 + b * z i.1 = _
    rw [hy, hz, ← add_mul, hab, one_mul]

/-- The usual cubical boundary has a basis of contractible relative neighborhoods. -/
instance unitCubeBoundaryStronglyLocallyContractible (m : ℕ) :
    StronglyLocallyContractibleSpace (unitCubeBoundary m) :=
  stronglyLocallyContractibleSpace_of_starConvexBalls
    ((isEmbedding_realCubeCoordinates m).comp IsEmbedding.subtypeVal)
    exists_starConvex_unitCubeBoundary_ball

/-- Split a cube into its first `m` and last `k` coordinates. -/
@[expose] def splitCube (m k : ℕ) : UnitCube (m + k) ≃ₜ UnitCube m × UnitCube k :=
  (Homeomorph.piCongrLeft (Y := fun _ ↦ unitInterval) finSumFinEquiv).symm.trans
    (Homeomorph.sumPiEquivProdPi (Fin m) (Fin k) fun _ ↦ unitInterval)

@[simp] theorem splitCube_prefix (m k : ℕ) (x : UnitCube (m + k)) (i : Fin m) :
    (splitCube m k x).1 i = x (Fin.castAdd k i) :=
  rfl

@[simp] theorem splitCube_suffix (m k : ℕ) (x : UnitCube (m + k)) (i : Fin k) :
    (splitCube m k x).2 i = x (Fin.natAdd m i) :=
  rfl

/-- Append a final interval coordinate to a finite cube. -/
def appendCoordinate (m : ℕ) : UnitCube m × unitInterval ≃ₜ UnitCube (m + 1) :=
  ((Homeomorph.refl (UnitCube m)).prodCongr
    (Homeomorph.funUnique (Fin 1) unitInterval).symm).trans (splitCube m 1).symm

@[simp] theorem appendCoordinate_prefix (m : ℕ) (x : UnitCube m) (t : unitInterval)
    (i : Fin m) : appendCoordinate m (x, t) i.castSucc = x i := by
  have h := congrArg (fun y : UnitCube m × UnitCube 1 ↦ y.1 i)
    ((splitCube m 1).apply_symm_apply (x, (Homeomorph.funUnique (Fin 1) unitInterval).symm t))
  exact h

@[simp] theorem appendCoordinate_last (m : ℕ) (x : UnitCube m) (t : unitInterval) :
    appendCoordinate m (x, t) (Fin.last m) = t := by
  have h := congrArg (fun y : UnitCube m × UnitCube 1 ↦ y.2 0)
    ((splitCube m 1).apply_symm_apply (x, (Homeomorph.funUnique (Fin 1) unitInterval).symm t))
  exact h

/-- The coordinate held constant beyond the finite cube. -/
def midpoint : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The height of the stage of dimension `n+1`. -/
def stageHeight (n : ℕ) : ℝ := 1 / (n + 2 : ℝ)

private def ambientLift : HilbertCube × unitInterval ≃ₜ TotalSpaceU.{0} :=
  (Homeomorph.ulift.symm : HilbertCube ≃ₜ HilbertCubeU.{0}).prodCongr
    (Homeomorph.ulift.symm : unitInterval ≃ₜ IntervalU.{0})

private def tallStage (n : ℕ) : C(UnitCube (n + 1), HilbertCube × unitInterval) :=
  ⟨fun x ↦ ambientLift.symm (stageEmbedding.{0} (n + 1)
      (ULift.up (appendCoordinate (n + 1) (x, midpoint)))),
    ambientLift.symm.continuous.comp ((stageEmbedding.{0} (n + 1)).continuous.comp
      (continuous_uliftUp.comp ((appendCoordinate (n + 1)).continuous.comp
        (continuous_id.prodMk continuous_const))))⟩

/-- The original abelian stage embedding in `Q × I`. -/
def cubicalStage (n : ℕ) : C(UnitCube (n + 1), HilbertCube × unitInterval) :=
  ⟨fun x ↦ (fun i ↦ if i < n + 2 then (tallStage n x).1 i else midpoint, (tallStage n x).2),
    (continuous_pi fun i ↦ by
      by_cases hi : i < n + 2
      · simp only [hi, ite_true]
        exact (continuous_apply i).comp (tallStage n).continuous.fst
      · simp only [hi, ite_false]
        exact continuous_const).prodMk (tallStage n).continuous.snd⟩

@[simp] theorem cubicalStage_prefix (n : ℕ) (x : UnitCube (n + 1)) (i : Fin (n + 1)) :
    (cubicalStage n x).1 i = x i := by
  have hi : i.val < n + 2 := by omega
  change (if i.val < n + 2 then
    if h : i.val < n + 2 then appendCoordinate (n + 1) (x, midpoint) ⟨i, h⟩ else 0
    else midpoint) = x i
  simp only [hi, ite_true, ↓reduceDIte]
  rw [show (⟨i.val, hi⟩ : Fin (n + 2)) = i.castSucc from Fin.ext rfl]
  exact appendCoordinate_prefix (n + 1) x midpoint i

@[simp] theorem cubicalStage_tail (n : ℕ) (x : UnitCube (n + 1)) (i : ℕ) (hi : n + 1 ≤ i) :
    (cubicalStage n x).1 i = midpoint := by
  by_cases h : i < n + 2
  · have he : i = n + 1 := by omega
    subst i
    change (if n + 1 < n + 2 then if h : n + 1 < n + 2 then
      appendCoordinate (n + 1) (x, midpoint) ⟨n + 1, h⟩ else 0 else midpoint) = midpoint
    simp only [h, ite_true, ↓reduceDIte]
    rw [show (⟨n + 1, h⟩ : Fin (n + 2)) = Fin.last (n + 1) from Fin.ext rfl]
    exact appendCoordinate_last (n + 1) x midpoint
  · change (if i < n + 2 then _ else midpoint) = midpoint
    simp only [h, ite_false]

@[simp] theorem cubicalStage_height (n : ℕ) (x : UnitCube (n + 1)) :
    ((cubicalStage n x).2 : ℝ) = stageHeight n := by
  change 1 / ((↑(n + 1) : ℝ) + 1) = _
  simp only [Nat.cast_add, Nat.cast_one, stageHeight]
  ring_nf

/-- Forget the height and all but the first `m` coordinates. -/
def collapseCoordinates (m : ℕ) : C(HilbertCube × unitInterval, UnitCube m) :=
  ⟨fun p i ↦ p.1 i, continuous_pi fun i ↦ (continuous_apply i.val).comp continuous_fst⟩

theorem collapseCoordinates_cubicalStage (n : ℕ) :
    (collapseCoordinates (n + 1)).comp (cubicalStage n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  funext i
  exact cubicalStage_prefix n x i

theorem isClosedEmbedding_cubicalStage (n : ℕ) : IsClosedEmbedding (cubicalStage n) := by
  refine (cubicalStage n).continuous.isClosedEmbedding ?_
  intro x y h
  funext i
  simpa only [cubicalStage_prefix] using congrArg (fun p : HilbertCube × unitInterval ↦ p.1 i) h

/-- The strip `Q × [0, ε)`. -/
def heightStrip (ε : ℝ) : Opens (HilbertCube × unitInterval) :=
  ⟨{p | (p.2 : ℝ) < ε},
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩

/-- A product neighbourhood controlling the first `m` coordinates and the height. -/
def boxStrip {m : ℕ} (J : Fin m → BasicUnitInterval) (ε : ℝ) :
    Opens (HilbertCube × unitInterval) :=
  ⟨{p | (∀ i : Fin m, p.1 i ∈ (J i).set) ∧ (p.2 : ℝ) < ε}, by
    change IsOpen ({p : HilbertCube × unitInterval | ∀ i : Fin m, p.1 i ∈ (J i).set} ∩
      (heightStrip ε : Set _))
    apply IsOpen.inter _ (heightStrip ε).isOpen
    have h : {p : HilbertCube × unitInterval | ∀ i : Fin m, p.1 i ∈ (J i).set} =
        ⋂ i : Fin m, (fun p : HilbertCube × unitInterval ↦ p.1 i) ⁻¹' (J i).set := by
      ext p
      simp
    rw [h]
    exact isOpen_iInter_of_finite fun i ↦ (J i).isOpen.preimage
      ((continuous_apply i.val).comp continuous_fst)⟩

theorem cubicalStage_preimage_strip (n : ℕ) (ε : ℝ) :
    Opens.comap (cubicalStage n) (heightStrip ε) =
      if stageHeight n < ε then ⊤ else ⊥ := by
  classical
  ext x
  change ((cubicalStage n x).2 : ℝ) < ε ↔ _
  rw [cubicalStage_height]
  by_cases h : stageHeight n < ε <;> simp [h]

/-- The reciprocal-height strips retain exactly a tail of the stages. -/
theorem cubicalStage_preimage_reciprocal_strip (n N : ℕ) :
    Opens.comap (cubicalStage n) (heightStrip (1 / (N + 1 : ℝ))) =
      if N ≤ n then ⊤ else ⊥ := by
  rw [cubicalStage_preimage_strip]
  have h : stageHeight n < 1 / (N + 1 : ℝ) ↔ N ≤ n := by
    unfold stageHeight
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    have hcast : ((N : ℝ) + 1 < (n : ℝ) + 2) ↔ N + 1 < n + 2 := by exact_mod_cast Iff.rfl
    rw [hcast]
    omega
  simp only [h]

theorem heightStrip_mono : Monotone heightStrip :=
  fun _ _ h _ hp ↦ lt_of_lt_of_le hp h

theorem reciprocalStrip_antitone :
    Antitone (fun N : ℕ ↦ heightStrip (1 / (N + 1 : ℝ))) := by
  intro N M h
  apply heightStrip_mono
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- The restriction between reciprocal strips is the identity on each
retained stage, under the whole-cube identifications. -/
theorem cubicalStage_restrict_reciprocal_strip {C : Type*} [Category C]
    {n N M : ℕ} (hNM : N ≤ M) (hMn : M ≤ n) (F : (Opens (UnitCube (n + 1)))ᵒᵖ ⥤ C) :
    let U := Opens.comap (cubicalStage n) (heightStrip (1 / (N + 1 : ℝ)))
    let V := Opens.comap (cubicalStage n) (heightStrip (1 / (M + 1 : ℝ)))
    let hU : U = ⊤ := by
      simp only [U, cubicalStage_preimage_reciprocal_strip, hNM.trans hMn, ite_true]
    let hV : V = ⊤ := by
      simp only [V, cubicalStage_preimage_reciprocal_strip, hMn, ite_true]
    let hVU : V ≤ U := fun _ hx ↦ reciprocalStrip_antitone hNM hx
    F.map ((eqToHom (congrArg op hU.symm)) ≫
      (homOfLE hVU).op ≫
        eqToHom (congrArg op hV)) = 𝟙 (F.obj (op ⊤)) := by
  dsimp only
  rw [show _ ≫ _ ≫ _ = 𝟙 (op (⊤ : Opens (UnitCube (n + 1)))) from Subsingleton.elim _ _,
    F.map_id]

theorem cubicalStage_preimage_box {m n : ℕ} (J : Fin m → BasicUnitInterval)
    (ε : ℝ) (hm : m ≤ n + 1) :
    Opens.comap (cubicalStage n) (boxStrip J ε) =
      if stageHeight n < ε then cubeOpenBox hm J else ⊥ := by
  classical
  ext x
  change ((∀ i : Fin m, (cubicalStage n x).1 i ∈ (J i).set) ∧
    ((cubicalStage n x).2 : ℝ) < ε) ↔ _
  rw [cubicalStage_height]
  have hprefix (i : Fin m) : (cubicalStage n x).1 i = x (Fin.castLE hm i) :=
    cubicalStage_prefix n x (Fin.castLE hm i)
  simp only [hprefix]
  by_cases h : stageHeight n < ε
  · simp only [h, ite_true, and_true]
    rfl
  · simp [h]

theorem cubicalStage_preimage_box_eq_bot {m n : ℕ} (J : Fin m → BasicUnitInterval)
    {ε : ℝ} (hε : ε ≤ stageHeight n) :
    Opens.comap (cubicalStage n) (boxStrip J ε) = ⊥ := by
  ext x
  change ((∀ i : Fin m, (cubicalStage n x).1 i ∈ (J i).set) ∧
    ((cubicalStage n x).2 : ℝ) < ε) ↔ False
  rw [cubicalStage_height]
  exact ⟨fun hx ↦ (not_lt_of_ge hε) hx.2, False.elim⟩

/-- At every point of the height-zero fibre one can control arbitrarily many
coordinates and suppress every stage of dimension smaller than that prefix. -/
theorem exists_boxStrip_subset (k : ℕ) (q : HilbertCube)
    (U : Opens (HilbertCube × unitInterval)) (hq : (q, (0 : unitInterval)) ∈ U) :
    ∃ (m : ℕ) (J : Fin m → BasicUnitInterval) (ε : ℝ),
      k + 1 ≤ m ∧ 0 < ε ∧ ε < 1 / (m + 1 : ℝ) ∧ (q, 0) ∈ boxStrip J ε ∧
      boxStrip J ε ≤ U := by
  let e : ULift.{1} TotalSpaceU.{0} ≃ₜ HilbertCube × unitInterval :=
    Homeomorph.ulift.trans ambientLift.symm
  obtain ⟨m, hm, J, ε, hε, hεm, hJ, hbox⟩ :=
    exists_box_strip_subset k (ULift.up (ULift.up q)) (e.symm.opensCongr U) hq
  refine ⟨m, J, ε, hm, hε, hεm, ⟨hJ, hε⟩, ?_⟩
  intro p hp
  exact hbox (ULift.up (ULift.up p.1, ULift.up p.2)) hp.1 hp.2

theorem cubicalStage_preimage_box_of_small_dimension {m n : ℕ} (J : Fin m → BasicUnitInterval)
    {ε : ℝ} (hε : ε < 1 / (m + 1 : ℝ)) (hn : n + 1 < m) :
    Opens.comap (cubicalStage n) (boxStrip J ε) = ⊥ := by
  apply cubicalStage_preimage_box_eq_bot J
  refine hε.le.trans (one_div_le_one_div_of_le (by positivity) ?_)
  have h : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn.le
  linarith

/-- Under the coordinate split, the boundary is the union of the two product faces. -/
theorem splitCube_mem_boundary (m k : ℕ) (x : UnitCube (m + k)) :
    x ∈ unitCubeBoundary (m + k) ↔
      (splitCube m k x).1 ∈ unitCubeBoundary m ∨ (splitCube m k x).2 ∈ unitCubeBoundary k := by
  change (∃ i, x i = 0 ∨ x i = 1) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.addCases (m := m) (n := k)
      (motive := fun i ↦ (x i = 0 ∨ x i = 1) → _)
      (fun i hi ↦ Or.inl ⟨i, by simpa only [splitCube_prefix] using hi⟩)
      (fun i hi ↦ Or.inr ⟨i, by simpa only [splitCube_suffix] using hi⟩) i hi
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd k i, by simpa only [splitCube_prefix] using hi⟩
    · exact ⟨Fin.natAdd m i, by simpa only [splitCube_suffix] using hi⟩

/-- Split a stage cube at the length of the chosen prefix. -/
def splitStageCube {m n : ℕ} (hm : m ≤ n + 1) :
    UnitCube (n + 1) ≃ₜ UnitCube m × UnitCube (n + 1 - m) :=
  (Homeomorph.piCongrLeft (Y := fun _ ↦ unitInterval)
    (finCongr (Nat.add_sub_of_le hm))).symm.trans (splitCube m (n + 1 - m))

@[simp] theorem splitStageCube_prefix {m n : ℕ} (hm : m ≤ n + 1)
    (x : UnitCube (n + 1)) (i : Fin m) :
    (splitStageCube hm x).1 i = x (Fin.castLE hm i) := by
  simp only [splitStageCube, Homeomorph.trans_apply, splitCube_prefix]
  rfl

theorem splitStageCube_mem_boundary {m n : ℕ} (hm : m ≤ n + 1) (x : UnitCube (n + 1)) :
    x ∈ unitCubeBoundary (n + 1) ↔
      (splitStageCube hm x).1 ∈ unitCubeBoundary m ∨
        (splitStageCube hm x).2 ∈ unitCubeBoundary (n + 1 - m) := by
  let e := finCongr (Nat.add_sub_of_le hm)
  let u := (Homeomorph.piCongrLeft (Y := fun _ ↦ unitInterval) e).symm x
  have hu : x ∈ unitCubeBoundary (n + 1) ↔ u ∈ unitCubeBoundary (m + (n + 1 - m)) :=
    e.symm.exists_congr_left (p := fun i ↦ x i = 0 ∨ x i = 1)
  exact hu.trans (splitCube_mem_boundary m (n + 1 - m) u)

/-- The product of the prescribed coordinate intervals, with its subspace topology. -/
abbrev PrefixBox {m : ℕ} (J : Fin m → BasicUnitInterval) :=
  {a : UnitCube m // ∀ i, a i ∈ (J i).set}

/-- The pulled-back open is the controlled prefix times the free cube. -/
def stageBoxSplit {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    cubeOpenBox hm J ≃ₜ PrefixBox J × UnitCube (n + 1 - m) :=
  ((splitStageCube hm).subtype (q := fun p ↦ p ∈
    {a | ∀ i, a i ∈ (J i).set} ×ˢ (univ : Set (UnitCube (n + 1 - m)))) (by
      intro x
      change (∀ i, x (Fin.castLE hm i) ∈ (J i).set) ↔ _
      simp)).trans ((Homeomorph.Set.prod _ _).trans
        ((Homeomorph.refl (PrefixBox J)).prodCongr (Homeomorph.Set.univ _)))

theorem stageBoxSplit_mem_boundary {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval)
    (x : cubeOpenBox hm J) :
    x.val ∈ unitCubeBoundary (n + 1) ↔
      (stageBoxSplit hm J x).1.val ∈ unitCubeBoundary m ∨
        (stageBoxSplit hm J x).2 ∈ unitCubeBoundary (n + 1 - m) :=
  splitStageCube_mem_boundary hm x.val

private def basicIntervalAnchor : (J : BasicUnitInterval) → J.set
  | .left _ hb _ => ⟨0, hb⟩
  | .right _ _ ha => ⟨1, ha⟩
  | .mid a b ha hab hb =>
      ⟨⟨(a + b) / 2, by constructor <;> linarith⟩, by
        change a < (a + b) / 2 ∧ (a + b) / 2 < b
        constructor <;> linarith⟩

private theorem basicIntervalAnchor_of_endpoint (J : BasicUnitInterval) (t : unitInterval)
    (ht : t ∈ J.set) (he : t = 0 ∨ t = 1) : (basicIntervalAnchor J).val = t := by
  rcases he with rfl | rfl
  · cases J with
    | left => rfl
    | right a ha _ => exact (not_lt_of_ge ha.le ht).elim
    | mid a b ha _ _ => exact (not_lt_of_ge ha.le ht.1).elim
  · cases J with
    | left b _ hb => exact (not_lt_of_ge hb.le ht).elim
    | right => rfl
    | mid a b _ _ hb => exact (not_lt_of_ge hb.le ht.2).elim

private theorem basicIntervalAnchor_mem_endpoint_iff (J : BasicUnitInterval) :
    (basicIntervalAnchor J).val = 0 ∨ (basicIntervalAnchor J).val = 1 ↔
      (0 : unitInterval) ∈ J.set ∨ (1 : unitInterval) ∈ J.set := by
  constructor
  · rcases J with ⟨b, hb, _⟩ | ⟨a, _, ha⟩ | ⟨a, b, ha, hab, hb⟩
    · exact fun _ ↦ Or.inl hb
    · exact fun _ ↦ Or.inr ha
    · rintro (h | h)
      · have e : (a + b) / 2 = 0 := congrArg Subtype.val h
        linarith
      · have e : (a + b) / 2 = 1 := congrArg Subtype.val h
        linarith
  · rintro (h | h)
    · exact Or.inl (basicIntervalAnchor_of_endpoint J 0 h (Or.inl rfl))
    · exact Or.inr (basicIntervalAnchor_of_endpoint J 1 h (Or.inr rfl))

private theorem basicInterval_ordConnected (J : BasicUnitInterval) : OrdConnected J.set := by
  have hmono : Monotone (Subtype.val : unitInterval → ℝ) := fun _ _ h ↦ h
  cases J with
  | left b _ _ => exact (ordConnected_Iio (a := b)).preimage_mono hmono
  | right a _ _ => exact (ordConnected_Ioi (a := a)).preimage_mono hmono
  | mid a b _ _ _ => exact (ordConnected_Ioo (a := a) (b := b)).preimage_mono hmono

private theorem basicInterval_convexComb_mem (J : BasicUnitInterval) (x y t : unitInterval)
    (hx : x ∈ J.set) (hy : y ∈ J.set) : Icc.convexComb x y t ∈ J.set := by
  rcases le_total x y with h | h
  · exact (basicInterval_ordConnected J).out hx hy
      ⟨Icc.le_convexComb h t, Icc.convexComb_le h t⟩
  · rw [← Icc.convexComb_symm y x t]
    exact (basicInterval_ordConnected J).out hy hx
      ⟨Icc.le_convexComb h _, Icc.convexComb_le h _⟩

/-- The chosen endpoint of each one-sided interval, or the midpoint of an interior interval. -/
def prefixAnchor {m : ℕ} (J : Fin m → BasicUnitInterval) : PrefixBox J :=
  ⟨fun i ↦ (basicIntervalAnchor (J i)).val, fun i ↦ (basicIntervalAnchor (J i)).property⟩

/-- The linear contraction of the prefix intervals, fixing each endpoint present. -/
def prefixContraction {m : ℕ} (J : Fin m → BasicUnitInterval) :
    ContinuousMap.Homotopy (ContinuousMap.id (PrefixBox J)) (ContinuousMap.const _ (prefixAnchor J)) where
  toFun p := ⟨fun i ↦ Icc.convexComb (p.2.val i) ((prefixAnchor J).val i) p.1, fun i ↦
    basicInterval_convexComb_mem (J i) _ _ _ (p.2.property i) ((prefixAnchor J).property i)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    let f (p : unitInterval × PrefixBox J) := (p.2.val i, (prefixAnchor J).val i, p.1)
    have hf : Continuous f :=
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_fst)
    exact (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp hf
  map_zero_left x := Subtype.ext (funext fun i ↦ Icc.convexComb_zero _ _)
  map_one_left x := Subtype.ext (funext fun i ↦ Icc.convexComb_one _ _)

theorem prefixContraction_fixes_endpoint {m : ℕ} (J : Fin m → BasicUnitInterval)
    (t : unitInterval) (x : PrefixBox J) (i : Fin m)
    (h : x.val i = 0 ∨ x.val i = 1) :
    (prefixContraction J (t, x)).val i = x.val i := by
  change Icc.convexComb (x.val i) ((prefixAnchor J).val i) t = x.val i
  have he : (prefixAnchor J).val i = x.val i :=
    basicIntervalAnchor_of_endpoint (J i) _ (x.property i) h
  rw [he, Icc.convexComb_eq]

/-- The prefix contraction on the literal preimage box, keeping every free coordinate fixed. -/
def stageBoxCollapse {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    C(cubeOpenBox hm J, cubeOpenBox hm J) :=
  ((stageBoxSplit hm J).symm : C(PrefixBox J × UnitCube (n + 1 - m), cubeOpenBox hm J)).comp
    (((ContinuousMap.const (PrefixBox J) (prefixAnchor J)).prodMap (ContinuousMap.id _)).comp
      (stageBoxSplit hm J : C(cubeOpenBox hm J, PrefixBox J × UnitCube (n + 1 - m))))

/-- The retraction of a stage box onto its free slice is a homotopy of the actual pair. -/
def stageBoxDeformation {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    ContinuousMap.HomotopyWith (ContinuousMap.id _) (stageBoxCollapse hm J)
      (fun f ↦ ∀ x, x.val ∈ unitCubeBoundary (n + 1) → (f x).val ∈ unitCubeBoundary (n + 1)) := by
  let e := stageBoxSplit hm J
  let forward : C(cubeOpenBox hm J, PrefixBox J × UnitCube (n + 1 - m)) := e
  let backward : C(PrefixBox J × UnitCube (n + 1 - m), cubeOpenBox hm J) := e.symm
  let H := (prefixContraction J).prodMap (ContinuousMap.Homotopy.refl
    (ContinuousMap.id (UnitCube (n + 1 - m))))
  let K := (ContinuousMap.Homotopy.refl backward).comp (H.compContinuousMap forward)
  refine ⟨K.cast (by apply ContinuousMap.ext; exact e.symm_apply_apply) rfl, ?_⟩
  intro t x hx
  change (e.symm (prefixContraction J (t, (e x).1), (e x).2)).val ∈ unitCubeBoundary (n + 1)
  rw [stageBoxSplit_mem_boundary hm J, e.apply_symm_apply]
  rcases (stageBoxSplit_mem_boundary hm J x).mp hx with hp | hs
  · obtain ⟨i, hi⟩ := hp
    exact Or.inl ⟨i, by rwa [prefixContraction_fixes_endpoint J t (e x).1 i hi]⟩
  · exact Or.inr hs

theorem stageBoxDeformation_fixes_slice {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) (t : unitInterval) (x : cubeOpenBox hm J)
    (hx : (stageBoxSplit hm J x).1 = prefixAnchor J) :
    stageBoxDeformation hm J (t, x) = x := by
  let e := stageBoxSplit hm J
  change e.symm (prefixContraction J (t, (e x).1), (e x).2) = x
  have h : prefixContraction J (t, (e x).1) = (e x).1 := by
    change prefixContraction J (t, (stageBoxSplit hm J x).1) = (stageBoxSplit hm J x).1
    rw [hx]
    exact Subtype.ext (funext fun _ ↦ Icc.convexComb_eq _ _)
  rw [h]
  exact e.symm_apply_apply x

/-- The boundary on the free slice is the whole slice if any controlled
interval meets an endpoint, and otherwise the boundary of the free cube. -/
theorem stageBoxCollapse_mem_boundary {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) (x : cubeOpenBox hm J) :
    (stageBoxCollapse hm J x).val ∈ unitCubeBoundary (n + 1) ↔
      (∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set) ∨
        (stageBoxSplit hm J x).2 ∈ unitCubeBoundary (n + 1 - m) := by
  have hs : stageBoxSplit hm J (stageBoxCollapse hm J x) =
      (prefixAnchor J, (stageBoxSplit hm J x).2) :=
    (stageBoxSplit hm J).apply_symm_apply _
  rw [stageBoxSplit_mem_boundary hm J, hs]
  change (∃ i, (basicIntervalAnchor (J i)).val = 0 ∨ (basicIntervalAnchor (J i)).val = 1) ∨ _ ↔ _
  simp only [basicIntervalAnchor_mem_endpoint_iff]

end HigherToposTheory.DerivedProperBaseChange

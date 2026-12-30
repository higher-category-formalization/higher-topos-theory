module

public import HigherToposTheory.Chapter5.SimplicialDiskAttachment
public import HigherToposTheory.Chapter5.NormalizedSimplicialPairs

import HigherToposTheory.Chapter1.TypesPushouts
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Nondegenerate simplices added by the disk attachment

The new nondegenerate simplices are exactly the labelled top simplices.
The labels keep disk interiors distinct even when attaching maps coincide.
-/

public section

open CategoryTheory Limits SSet Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

private abbrev evalAt (k : ℕ) := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋k⦌)

private def degreeSigmaIso {J : Type u} (A : J → SSet.{u}) (k : ℕ) :
    (∐ A : SSet.{u}) _⦋k⦌ ≅ (Σ j, A j _⦋k⦌) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit (evalAt k) A (Sigma.ι A) (coproductIsCoproduct A))
    (Types.coproductColimitCocone (fun j ↦ A j _⦋k⦌)).isColimit

private theorem degreeSigmaIso_ι {J : Type u} (A : J → SSet.{u}) (k : ℕ) (j : J)
    (x : A j _⦋k⦌) :
    (degreeSigmaIso A k).hom ((Sigma.ι A j).app _ x) = ⟨j, x⟩ :=
  ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit (evalAt k) A (Sigma.ι A) (coproductIsCoproduct A))
    (Types.coproductColimitCocone (fun j ↦ A j _⦋k⦌)).isColimit ⟨j⟩) x

private theorem degreeSigma_exists {J : Type u} (A : J → SSet.{u}) (k : ℕ)
    (z : (∐ A : SSet.{u}) _⦋k⦌) : ∃ j x, (Sigma.ι A j).app _ x = z := by
  generalize hz : (degreeSigmaIso A k).hom z = w
  obtain ⟨j, x⟩ := w
  have hinj := (mono_iff_injective (degreeSigmaIso A k).hom).1 inferInstance
  exact ⟨j, x, hinj ((degreeSigmaIso_ι _ _ _ _).trans hz.symm)⟩

private abbrev sheet (J : Type u) (n : ℕ) (j : J) :=
  Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} n).right) j

private theorem sheet_mem_range {J : Type u} {n k : ℕ} (j : J) (x : (Δ[n] : SSet.{u}) _⦋k⦌) :
    (sheet J n j).app (op ⦋k⦌) x ∈ Set.range ((boundariesIn J n).app (op ⦋k⦌)) ↔
      x ∈ (boundary n).obj (op ⦋k⦌) := by
  have hs (a : J) (y : (simplexDiskPair.{u} n).left _⦋k⦌) :
      (boundariesIn J n).app _ ((Sigma.ι (fun _ : J ↦ (simplexDiskPair n).left) a).app _ y) =
        (sheet J n a).app _ y.val := by
    have h : Sigma.ι (fun _ : J ↦ (simplexDiskPair n).left) a ≫ boundariesIn J n =
        (simplexDiskPair n).hom ≫ sheet J n a := Sigma.ι_map _ _
    exact ConcreteCategory.congr_hom ((evalAt k).congr_map h) y
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, y, rfl⟩ := degreeSigma_exists (fun _ : J ↦ (simplexDiskPair n).left) k w
    rw [hs] at hw
    let A := fun _ : J ↦ (simplexDiskPair.{u} n).right
    have h := congrArg (fun z ↦ (degreeSigmaIso A k).hom z) hw
    change (degreeSigmaIso A k).hom ((Sigma.ι A a).app (op ⦋k⦌) y.val) =
      (degreeSigmaIso A k).hom ((Sigma.ι A j).app (op ⦋k⦌) x) at h
    have h' : (⟨a, y.val⟩ : Σ _ : J, (Δ[n] : SSet.{u}) _⦋k⦌) = ⟨j, x⟩ :=
      (degreeSigmaIso_ι A k a y.val).symm.trans (h.trans (degreeSigmaIso_ι A k j x))
    have he : y.val = x := congrArg (fun z : Σ _ : J, (Δ[n] : SSet.{u}) _⦋k⦌ ↦ z.2) h'
    exact he ▸ y.property
  · intro hx
    exact ⟨(Sigma.ι (fun _ : J ↦ (simplexDiskPair n).left) j).app _ ⟨x, hx⟩, hs j ⟨x, hx⟩⟩

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

private theorem cell_app {k : ℕ} (j : J) (x : (Δ[n] : SSet.{u}) _⦋k⦌) :
    (simplicialCell disks j).app (op ⦋k⦌) x =
      (simplicialSheetsIn disks).app (op ⦋k⦌) ((sheet J n j).app (op ⦋k⦌) x) := rfl

private theorem degreePushout (k : ℕ) :
    IsPushout ((attachingMaps disks).app (op ⦋k⦌)) ((boundariesIn J n).app (op ⦋k⦌))
      ((simplicialOldIn disks).app (op ⦋k⦌)) ((simplicialSheetsIn disks).app (op ⦋k⦌)) :=
  (IsPushout.of_hasPushout (attachingMaps disks) (boundariesIn J n)).map (evalAt k)

private theorem cell_app_notMem_old {k : ℕ} (j : J) (x : (Δ[n] : SSet.{u}) _⦋k⦌)
    (hx : x ∉ (boundary n).obj (op ⦋k⦌)) :
    (simplicialCell disks j).app (op ⦋k⦌) x ∉
      Set.range ((simplicialOldIn disks).app (op ⦋k⦌)) := by
  rintro ⟨z, hz⟩
  have hi : Function.Injective ((boundariesIn J n).app (op ⦋k⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have h := Types.isPullback_of_isPushout (degreePushout disks k).flip hi
  obtain ⟨a, ha, _⟩ :=
    Types.exists_of_isPullback h ((sheet J n j).app _ x) z ((cell_app disks j x).symm.trans hz.symm)
  exact hx ((sheet_mem_range j x).1 ⟨a, ha⟩)

private theorem cell_app_exists {k : ℕ} (z : simplicialAttachment disks _⦋k⦌)
    (hz : z ∉ Set.range ((simplicialOldIn disks).app (op ⦋k⦌))) :
    ∃ (j : J) (x : (Δ[n] : SSet.{u}) _⦋k⦌),
      (simplicialCell disks j).app (op ⦋k⦌) x = z ∧ x ∉ (boundary n).obj (op ⦋k⦌) := by
  rcases Types.eq_or_eq_of_isPushout' (degreePushout disks k) z with h | ⟨w, hw, hw'⟩
  · exact (hz h).elim
  · obtain ⟨j, x, rfl⟩ := degreeSigma_exists (fun _ : J ↦ (simplexDiskPair n).right) k w
    exact ⟨j, x, hw, fun hx ↦ hw' ((sheet_mem_range j x).2 hx)⟩

private theorem old_app_surjective {k : ℕ} (hk : k < n) :
    Function.Surjective ((simplicialOldIn disks).app (op ⦋k⦌)) := by
  intro z
  by_contra hz
  obtain ⟨j, x, _, hx⟩ := cell_app_exists disks z (fun ⟨w, hw⟩ ↦ hz ⟨w, hw⟩)
  exact hx (by rw [boundary_obj_eq_univ k n hk]; trivial)

abbrev topSimplex (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)

private theorem eq_topSimplex {x : (Δ[n] : SSet.{u}) _⦋n⦌}
    (hx : x ∉ (boundary n).obj (op ⦋n⦌)) : x = topSimplex n := by
  obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  have ha : Epi a := SimplexCategory.epi_iff_surjective.2 fun i ↦ by
    by_contra! hi
    apply hx ((mem_boundary_iff_notMem_range _).2 ⟨i, ?_⟩)
    rintro ⟨t, ht⟩
    exact hi t ((stdSimplex.objEquiv_symm_apply.{u} a t).symm.trans ht)
  rw [SimplexCategory.eq_id_of_epi a]

private theorem nd_cell_top (j : J) :
    (simplicialCell disks j).app (op ⦋n⦌) (topSimplex n) ∈
      (simplicialAttachment disks).nonDegenerate n := by
  rintro ⟨k, hk, d, z, hz⟩
  obtain ⟨y, rfl⟩ := old_app_surjective disks hk z
  have hn := ConcreteCategory.congr_hom ((simplicialOldIn disks).naturality d.op) y
  exact cell_app_notMem_old disks j (topSimplex n) (stdSimplex.notMem_boundary n)
    ⟨(TopCat.toSSet.obj X).map d.op y, hn.trans hz⟩

private theorem isDegenerate_cell {k : ℕ} (j : J) (x : (Δ[n] : SSet.{u}) _⦋k⦌)
    (hk : n < k) :
    (simplicialCell disks j).app (op ⦋k⦌) x ∈ (simplicialAttachment disks).degenerate k := by
  have hx : x ∈ (Δ[n] : SSet.{u}).degenerate k := by
    rw [SSet.degenerate_eq_univ_of_hasDimensionLT _ (n + 1) k hk]
    trivial
  obtain ⟨l, hl, d, y, rfl⟩ := hx
  exact ⟨l, hl, d, (simplicialCell disks j).app _ y,
    (ConcreteCategory.congr_hom ((simplicialCell disks j).naturality d.op) y).symm⟩

/-- A label gives the new nondegenerate top simplex of that disk. -/
def cellNewSimplex (j : J) : (simplicialAttachmentPair disks).NewSimplex n :=
  ⟨⟨(simplicialCell disks j).app _ (topSimplex n), nd_cell_top disks j⟩,
    fun h ↦ cell_app_notMem_old disks j (topSimplex n) (stdSimplex.notMem_boundary n)
      ((SSetPair.mem_range_nonDegenerateIn_iff _ _).1 h)⟩

theorem isEmpty_newSimplex (k : ℕ) (h : k ≠ n) :
    IsEmpty ((simplicialAttachmentPair disks).NewSimplex k) := by
  refine ⟨fun z ↦ ?_⟩
  have hz := fun h ↦ z.property ((SSetPair.mem_range_nonDegenerateIn_iff _ _).2 h)
  rcases lt_or_gt_of_ne h with hk | hk
  · exact hz (old_app_surjective disks hk z.val.val)
  · obtain ⟨j, x, hx, _⟩ := cell_app_exists disks z.val.val hz
    exact z.val.property (hx ▸ isDegenerate_cell disks j x hk)

/-- The new nondegenerate simplices in the attachment degree are indexed by
the actual characteristic maps. -/
def cellNewSimplexEquiv : J ≃ (simplicialAttachmentPair disks).NewSimplex n := by
  refine Equiv.ofBijective (cellNewSimplex disks) ⟨?_, ?_⟩
  · intro j l h
    have h' := congrArg (fun z : (simplicialAttachmentPair disks).NewSimplex n ↦ z.val.val) h
    change (simplicialCell disks j).app _ (topSimplex n) =
      (simplicialCell disks l).app _ (topSimplex n) at h'
    rw [cell_app, cell_app] at h'
    have hb : (sheet J n j).app (op ⦋n⦌) (topSimplex n) ∉
        Set.range ((boundariesIn J n).app (op ⦋n⦌)) :=
      fun h ↦ stdSimplex.notMem_boundary n ((sheet_mem_range j _).1 h)
    have ht := eq_of_isPushout_of_notMem_range (degreePushout disks n).flip hb h'
    let A := fun _ : J ↦ (simplexDiskPair.{u} n).right
    have ht' := congrArg (fun z ↦ (degreeSigmaIso A n).hom z) ht
    have hlabels : (⟨j, topSimplex n⟩ : Σ _ : J, (Δ[n] : SSet.{u}) _⦋n⦌) =
        ⟨l, topSimplex n⟩ :=
      (degreeSigmaIso_ι A n j (topSimplex n)).symm.trans
        (ht'.trans (degreeSigmaIso_ι A n l (topSimplex n)))
    exact congrArg Sigma.fst hlabels
  · intro z
    have hz := fun h ↦ z.property ((SSetPair.mem_range_nonDegenerateIn_iff _ _).2 h)
    obtain ⟨j, x, hx, hy⟩ := cell_app_exists disks z.val.val hz
    have ht := eq_topSimplex hy
    subst x
    exact ⟨j, Subtype.ext (Subtype.ext hx)⟩

@[simp]
theorem cellNewSimplexEquiv_apply (j : J) :
    cellNewSimplexEquiv disks j = cellNewSimplex disks j := by
  unfold cellNewSimplexEquiv
  rfl

/-- For the disk pair itself, the same top simplex is outside its boundary. -/
def diskNewSimplex (n : ℕ) : (simplexDiskPair.{u} n).NewSimplex n :=
  ⟨⟨topSimplex n, stdSimplex.objEquiv_symm_id_mem_nonDegenerate n⟩, by
    intro h
    obtain ⟨x, hx⟩ := (SSetPair.mem_range_nonDegenerateIn_iff _ _).1 h
    have ht : x.val = topSimplex n := hx
    apply stdSimplex.notMem_boundary n
    change topSimplex n ∈ (boundary n).obj (op ⦋n⦌)
    rw [← ht]
    exact x.property⟩

theorem simplicialCellPair_top (j : J) :
    (simplicialCellPair disks j).right.app (op ⦋n⦌) (diskNewSimplex n).val.val =
      (cellNewSimplex disks j).val.val := by
  unfold diskNewSimplex cellNewSimplex
  rfl

theorem isEmpty_diskNewSimplex (k : ℕ) (h : k ≠ n) :
    IsEmpty ((simplexDiskPair.{u} n).NewSimplex k) := by
  refine ⟨fun z ↦ ?_⟩
  rcases lt_or_gt_of_ne h with hk | hk
  · apply z.property
    apply (SSetPair.mem_range_nonDegenerateIn_iff _ _).2
    exact ⟨⟨z.val.val, by rw [boundary_obj_eq_univ k n hk]; trivial⟩, rfl⟩
  · exact (Nat.not_lt_of_ge hk) ((Δ[n] : SSet.{u}).dim_lt_of_nonDegenerate z.val (n + 1))

instance (n : ℕ) : Unique ((simplexDiskPair.{u} n).NewSimplex n) where
  default := diskNewSimplex n
  uniq z := Subtype.ext (Subtype.ext (by
    have hz : z.val.val ∈ (Δ[n] : SSet.{u}).nonDegenerate n := z.val.property
    rw [stdSimplex.nonDegenerate_top_dim] at hz
    exact hz))

end

end HigherToposTheory.RelativeDiskAttachment

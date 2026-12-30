module

public import HigherToposTheory.Chapter5.SimplicialDiskAttachment
public import HigherToposTheory.Chapter5.SimplicialDiskGenerators
public import HigherToposTheory.Chapter5.WallCoverCellBasis
public import HigherToposTheory.Chapter5.WallCoverRelativeHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

import HigherToposTheory.Chapter1.TypesPushouts
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Geometric null-cell stabilization

Attaching finitely many `m`-simplices along their full boundaries via the constant map
at a chosen vertex `k₀ : K _⦋0⦌` produces a finite simplicial pushout `K'` equipped with
a canonical split retraction `ρ : K' ⟶ K` (`ι ≫ ρ = 𝟙 K`) collapsing every attached
simplex to `k₀`.

For any target map `f : K ⟶ X` and classifying map `α : X ⟶ BG G`, the extended map
`f' = ρ ≫ f : K' ⟶ X` and its classifying map `f' ≫ α` factor through `ρ`. On the
equivariant normalized chain complex of the `G`-cover, this splits `C_*(K̃')` as the
biproduct `C_*(K̃) ⊞ FreeStalk_m(ℤ[G]^{(J)})`, with the induced map `f'_*` acting as `f_*`
on `C_*(K̃)` and `0` on the added free degree-`m` stalk summand. When `1 ≤ m`, each
attached `m`-cell with deck label `1` is itself the literal normalized cycle generating
its summand in `C_*(K̃')`.

This supplies the geometric stabilization step used in the Wall finiteness obstruction
argument for [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory.RelativeDiskAttachment
open scoped Simplicial

universe u

namespace HigherToposTheory.NullCellStabilization

noncomputable section

section SimplicialPushout

variable (K : SSet.{u}) (k₀ : K _⦋0⦌) (m : ℕ) (J : Type u)

/-- The constant full-boundary attaching map `∐ J, ∂Δ[m] ⟶ K` sending every boundary to `k₀`. -/
abbrev nullBoundaryMap : boundaries J m ⟶ K :=
  SSet.const k₀

@[reassoc (attr := simp)]
theorem ι_nullBoundaryMap (j : J) :
    Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).left) j ≫ nullBoundaryMap K k₀ m J =
      SSet.const k₀ :=
  SSet.comp_const _ k₀

/-- The simplicial pushout obtained from `K` by attaching a `J`-indexed family of `m`-simplices
along their full boundaries via the constant map at `k₀`. -/
abbrev nullCellStabilization : SSet.{u} :=
  pushout (nullBoundaryMap K k₀ m J) (boundariesIn J m)

/-- The canonical inclusion of the base simplicial set `K` into the null-cell stabilization. -/
abbrev inclusion : K ⟶ nullCellStabilization K k₀ m J :=
  pushout.inl _ _

/-- The map of the `J`-indexed coproduct of attached `m`-simplices into the stabilization. -/
abbrev sheetsIn : simplices J m ⟶ nullCellStabilization K k₀ m J :=
  pushout.inr _ _

/-- The pushout square defining `nullCellStabilization K k₀ m J`. -/
theorem isPushout :
    IsPushout (nullBoundaryMap K k₀ m J) (boundariesIn J m)
      (inclusion K k₀ m J) (sheetsIn K k₀ m J) :=
  IsPushout.of_hasPushout (nullBoundaryMap K k₀ m J) (boundariesIn J m)

/-- The characteristic map of the `j`-th attached `m`-simplex. -/
def cell (j : J) : (simplexDiskPair.{u} m).right ⟶ nullCellStabilization K k₀ m J :=
  Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).right) j ≫ sheetsIn K k₀ m J

instance mono_inclusion : Mono (inclusion K k₀ m J) :=
  (MorphismProperty.monomorphisms SSet.{u}).of_isPushout
    (isPushout K k₀ m J) (inferInstance : Mono (boundariesIn J m))

/-- The simplicial pair `(K, nullCellStabilization K k₀ m J)`. -/
abbrev pair : SSetPair.{u} :=
  SSetPair.of (inclusion K k₀ m J)

/-- The simplicial pair morphism representing the `j`-th attached `m`-simplex. -/
def cellPair (j : J) : simplexDiskPair.{u} m ⟶ pair K k₀ m J :=
  SSetPair.homMk (SSet.const k₀) (cell K k₀ m J j) (by
    change SSet.const k₀ ≫ inclusion K k₀ m J =
      (simplexDiskPair.{u} m).hom ≫
        (Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).right) j ≫ sheetsIn K k₀ m J)
    have hj : Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).left) j ≫ boundariesIn J m =
        (simplexDiskPair.{u} m).hom ≫ Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).right) j :=
      Sigma.ι_map _ _
    rw [← Category.assoc, ← hj, Category.assoc, ← pushout.condition, ι_nullBoundaryMap_assoc])

/-- Attaching finitely many null `m`-simplices to a finite simplicial set yields a finite
simplicial set. -/
instance finite [K.Finite] [Finite J] : (nullCellStabilization K k₀ m J).Finite := by
  have : ((simplexDiskPair.{u} m).right).Finite := inferInstanceAs (Δ[m] : SSet.{u}).Finite
  have : ((simplexDiskPair.{u} m).left).Finite :=
    inferInstanceAs (SSet.boundary.{u} m).toSSet.Finite
  have : (boundaries J m).Finite := inferInstance
  have : (simplices J m).Finite := inferInstance
  refine SSet.finite_of_isColimit
    (colimit.isColimit (span (nullBoundaryMap K k₀ m J) (boundariesIn J m))) ?_
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

/-- If `K` has dimension `< d`, then `nullCellStabilization K k₀ m J` has dimension
`< max d (m + 1)`. -/
theorem hasDimensionLT (d : ℕ) [K.HasDimensionLT d] :
    (nullCellStabilization K k₀ m J).HasDimensionLT (max d (m + 1)) := by
  have : K.HasDimensionLT (max d (m + 1)) :=
    SSet.hasDimensionLT_of_le K d (max d (m + 1)) (le_max_left d (m + 1))
  have : ((simplexDiskPair.{u} m).right).HasDimensionLT (max d (m + 1)) :=
    SSet.hasDimensionLT_of_le (Δ[m] : SSet.{u}) (m + 1) (max d (m + 1)) (le_max_right d (m + 1))
  have : ((𝟭 SSet.{u}).obj (simplexDiskPair.{u} m).right).HasDimensionLT (max d (m + 1)) := this
  have : ((simplexDiskPair.{u} m).left).HasDimensionLT (max d (m + 1)) :=
    SSet.hasDimensionLT_of_mono (simplexDiskPair.{u} m).hom (max d (m + 1))
  have : (boundaries J m).HasDimensionLT (max d (m + 1)) :=
    SSet.hasDimensionLT_of_isColimit (coproductIsCoproduct _) (fun _ ↦ by dsimp; infer_instance)
  have : (simplices J m).HasDimensionLT (max d (m + 1)) :=
    SSet.hasDimensionLT_of_isColimit (coproductIsCoproduct _) (fun _ ↦ by dsimp; infer_instance)
  refine SSet.hasDimensionLT_of_isColimit
    (colimit.isColimit (span (nullBoundaryMap K k₀ m J) (boundariesIn J m))) ?_
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

/-- The collapse retraction sending `K` identically to `K` and every attached `m`-simplex
constantly to `k₀`. -/
def retraction : nullCellStabilization K k₀ m J ⟶ K :=
  pushout.desc (𝟙 K) (SSet.const k₀) (by simp [nullBoundaryMap])

@[reassoc (attr := simp)]
theorem inclusion_comp_retraction :
    inclusion K k₀ m J ≫ retraction K k₀ m J = 𝟙 K :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem sheetsIn_comp_retraction :
    sheetsIn K k₀ m J ≫ retraction K k₀ m J = SSet.const k₀ :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem cell_comp_retraction (j : J) :
    cell K k₀ m J j ≫ retraction K k₀ m J = SSet.const k₀ := by
  rw [cell, Category.assoc, sheetsIn_comp_retraction, SSet.comp_const]

/-- Extend any map `f : K ⟶ X` across the null-cell stabilization by collapsing every
attached `m`-simplex to `k₀` and applying `f`. -/
def extend {X : SSet.{u}} (f : K ⟶ X) : nullCellStabilization K k₀ m J ⟶ X :=
  retraction K k₀ m J ≫ f

@[reassoc (attr := simp)]
theorem inclusion_comp_extend {X : SSet.{u}} (f : K ⟶ X) :
    inclusion K k₀ m J ≫ extend K k₀ m J f = f := by
  rw [extend, inclusion_comp_retraction_assoc]

@[reassoc (attr := simp)]
theorem cell_comp_extend {X : SSet.{u}} (f : K ⟶ X) (j : J) :
    cell K k₀ m J j ≫ extend K k₀ m J f = SSet.const (f.app (op ⦋0⦌) k₀) := by
  rw [extend, cell_comp_retraction_assoc, SSet.const_comp]

end SimplicialPushout

section NewSimplices

variable (K : SSet.{u}) (k₀ : K _⦋0⦌) (m : ℕ) (J : Type u)

private abbrev evalAt (k : ℕ) := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋k⦌)

private def degreeSigmaIso {I : Type u} (A : I → SSet.{u}) (k : ℕ) :
    (∐ A : SSet.{u}) _⦋k⦌ ≅ (Σ i, A i _⦋k⦌) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit (evalAt k) A (Sigma.ι A) (coproductIsCoproduct A))
    (Types.coproductColimitCocone (fun i ↦ A i _⦋k⦌)).isColimit

private theorem degreeSigmaIso_ι {I : Type u} (A : I → SSet.{u}) (k : ℕ) (i : I)
    (x : A i _⦋k⦌) :
    (degreeSigmaIso A k).hom ((Sigma.ι A i).app _ x) = ⟨i, x⟩ :=
  ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit (evalAt k) A (Sigma.ι A) (coproductIsCoproduct A))
    (Types.coproductColimitCocone (fun i ↦ A i _⦋k⦌)).isColimit ⟨i⟩) x

private theorem degreeSigma_exists {I : Type u} (A : I → SSet.{u}) (k : ℕ)
    (z : (∐ A : SSet.{u}) _⦋k⦌) : ∃ i x, (Sigma.ι A i).app _ x = z := by
  generalize hz : (degreeSigmaIso A k).hom z = w
  obtain ⟨i, x⟩ := w
  have hinj := (mono_iff_injective (degreeSigmaIso A k).hom).1 inferInstance
  exact ⟨i, x, hinj ((degreeSigmaIso_ι _ _ _ _).trans hz.symm)⟩

private abbrev sheet (J : Type u) (m : ℕ) (j : J) :=
  Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).right) j

private theorem sheet_mem_range {J : Type u} {m k : ℕ} (j : J) (x : (Δ[m] : SSet.{u}) _⦋k⦌) :
    (sheet J m j).app (op ⦋k⦌) x ∈ Set.range ((boundariesIn J m).app (op ⦋k⦌)) ↔
      x ∈ (boundary m).obj (op ⦋k⦌) := by
  have hs (a : J) (y : (simplexDiskPair.{u} m).left _⦋k⦌) :
      (boundariesIn J m).app _ ((Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).left) a).app _ y) =
        (sheet J m a).app _ y.val := by
    have h : Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).left) a ≫ boundariesIn J m =
        (simplexDiskPair.{u} m).hom ≫ sheet J m a := Sigma.ι_map _ _
    exact ConcreteCategory.congr_hom ((evalAt k).congr_map h) y
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, y, rfl⟩ := degreeSigma_exists (fun _ : J ↦ (simplexDiskPair.{u} m).left) k w
    rw [hs] at hw
    let A := fun _ : J ↦ (simplexDiskPair.{u} m).right
    have h := congrArg (fun z ↦ (degreeSigmaIso A k).hom z) hw
    change (degreeSigmaIso A k).hom ((Sigma.ι A a).app (op ⦋k⦌) y.val) =
      (degreeSigmaIso A k).hom ((Sigma.ι A j).app (op ⦋k⦌) x) at h
    have h' : (⟨a, y.val⟩ : Σ _ : J, (Δ[m] : SSet.{u}) _⦋k⦌) = ⟨j, x⟩ :=
      (degreeSigmaIso_ι A k a y.val).symm.trans (h.trans (degreeSigmaIso_ι A k j x))
    have he : y.val = x := congrArg (fun z : Σ _ : J, (Δ[m] : SSet.{u}) _⦋k⦌ ↦ z.2) h'
    exact he ▸ y.property
  · intro hx
    exact ⟨(Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} m).left) j).app _ ⟨x, hx⟩, hs j ⟨x, hx⟩⟩

private theorem cell_app {k : ℕ} (j : J) (x : (Δ[m] : SSet.{u}) _⦋k⦌) :
    (cell K k₀ m J j).app (op ⦋k⦌) x =
      (sheetsIn K k₀ m J).app (op ⦋k⦌) ((sheet J m j).app (op ⦋k⦌) x) := rfl

private theorem degreePushout (k : ℕ) :
    IsPushout ((nullBoundaryMap K k₀ m J).app (op ⦋k⦌)) ((boundariesIn J m).app (op ⦋k⦌))
      ((inclusion K k₀ m J).app (op ⦋k⦌)) ((sheetsIn K k₀ m J).app (op ⦋k⦌)) :=
  (isPushout K k₀ m J).map (evalAt k)

private theorem cell_app_notMem_old {k : ℕ} (j : J) (x : (Δ[m] : SSet.{u}) _⦋k⦌)
    (hx : x ∉ (boundary m).obj (op ⦋k⦌)) :
    (cell K k₀ m J j).app (op ⦋k⦌) x ∉ Set.range ((inclusion K k₀ m J).app (op ⦋k⦌)) := by
  rintro ⟨z, hz⟩
  have hi : Function.Injective ((boundariesIn J m).app (op ⦋k⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  have h := Types.isPullback_of_isPushout (degreePushout K k₀ m J k).flip hi
  obtain ⟨a, ha, _⟩ :=
    Types.exists_of_isPullback h ((sheet J m j).app _ x) z
      ((cell_app K k₀ m J j x).symm.trans hz.symm)
  exact hx ((sheet_mem_range j x).1 ⟨a, ha⟩)

private theorem cell_app_exists {k : ℕ} (z : (nullCellStabilization K k₀ m J) _⦋k⦌)
    (hz : z ∉ Set.range ((inclusion K k₀ m J).app (op ⦋k⦌))) :
    ∃ (j : J) (x : (Δ[m] : SSet.{u}) _⦋k⦌),
      (cell K k₀ m J j).app (op ⦋k⦌) x = z ∧ x ∉ (boundary m).obj (op ⦋k⦌) := by
  rcases Types.eq_or_eq_of_isPushout' (degreePushout K k₀ m J k) z with h | ⟨w, hw, hw'⟩
  · exact (hz h).elim
  · obtain ⟨j, x, rfl⟩ := degreeSigma_exists (fun _ : J ↦ (simplexDiskPair.{u} m).right) k w
    exact ⟨j, x, hw, fun hx ↦ hw' ((sheet_mem_range j x).2 hx)⟩

/-- Below dimension `m`, the inclusion `K ⟶ nullCellStabilization K k₀ m J` is a bijection on
`k`-simplices. In particular, for `m ≥ 2` it preserves the `1`-skeleton identically. -/
theorem inclusion_app_bijective {k : ℕ} (hk : k < m) :
    Function.Bijective ((inclusion K k₀ m J).app (op ⦋k⦌)) := by
  refine ⟨(mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _), ?_⟩
  intro z
  by_contra hz
  obtain ⟨j, x, _, hx⟩ := cell_app_exists K k₀ m J z (fun ⟨w, hw⟩ ↦ hz ⟨w, hw⟩)
  exact hx (by rw [boundary_obj_eq_univ k m hk]; trivial)

private theorem eq_topSimplex {n : ℕ} {x : (Δ[n] : SSet.{u}) _⦋n⦌}
    (hx : x ∉ (boundary n).obj (op ⦋n⦌)) : x = topSimplex n := by
  obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  have ha : Epi a := SimplexCategory.epi_iff_surjective.2 fun i ↦ by
    by_contra! hi
    apply hx ((mem_boundary_iff_notMem_range _).2 ⟨i, ?_⟩)
    rintro ⟨t, ht⟩
    exact hi t ((stdSimplex.objEquiv_symm_apply.{u} a t).symm.trans ht)
  rw [SimplexCategory.eq_id_of_epi a]

private theorem nd_cell_top (j : J) :
    (cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m) ∈
      (nullCellStabilization K k₀ m J).nonDegenerate m := by
  rintro ⟨k, hk, d, z, hz⟩
  obtain ⟨y, rfl⟩ := (inclusion_app_bijective K k₀ m J hk).2 z
  have hn := ConcreteCategory.congr_hom ((inclusion K k₀ m J).naturality d.op) y
  exact cell_app_notMem_old K k₀ m J j (topSimplex m) (stdSimplex.notMem_boundary m)
    ⟨K.map d.op y, hn.trans hz⟩

private theorem isDegenerate_cell {k : ℕ} (j : J) (x : (Δ[m] : SSet.{u}) _⦋k⦌) (hk : m < k) :
    (cell K k₀ m J j).app (op ⦋k⦌) x ∈ (nullCellStabilization K k₀ m J).degenerate k := by
  have hx : x ∈ (Δ[m] : SSet.{u}).degenerate k := by
    rw [SSet.degenerate_eq_univ_of_hasDimensionLT _ (m + 1) k hk]
    trivial
  obtain ⟨l, hl, d, y, rfl⟩ := hx
  exact ⟨l, hl, d, (cell K k₀ m J j).app _ y,
    (ConcreteCategory.congr_hom ((cell K k₀ m J j).naturality d.op) y).symm⟩

/-- The `j`-th attached `m`-simplex as a new nondegenerate simplex of `pair K k₀ m J`. -/
def cellNewSimplex (j : J) : (pair K k₀ m J).NewSimplex m :=
  ⟨⟨(cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), nd_cell_top K k₀ m J j⟩,
    fun h ↦ cell_app_notMem_old K k₀ m J j (topSimplex m) (stdSimplex.notMem_boundary m)
      ((SSetPair.mem_range_nonDegenerateIn_iff _ _).1 h)⟩

/-- Outside degree `m`, every nondegenerate simplex of `nullCellStabilization K k₀ m J` lies
in `K`. -/
theorem isEmpty_newSimplex (k : ℕ) (hk : k ≠ m) :
    IsEmpty ((pair K k₀ m J).NewSimplex k) := by
  refine ⟨fun z ↦ ?_⟩
  have hz := fun h ↦ z.property ((SSetPair.mem_range_nonDegenerateIn_iff _ _).2 h)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact hz ((inclusion_app_bijective K k₀ m J hlt).2 z.val.val)
  · obtain ⟨j, x, hx, _⟩ := cell_app_exists K k₀ m J z.val.val hz
    exact z.val.property (hx ▸ isDegenerate_cell K k₀ m J j x hgt)

/-- The new nondegenerate `m`-simplices of `nullCellStabilization K k₀ m J` are in bijection
with the indexing type `J`. -/
def cellNewSimplexEquiv : J ≃ (pair K k₀ m J).NewSimplex m := by
  refine Equiv.ofBijective (cellNewSimplex K k₀ m J) ⟨?_, ?_⟩
  · intro j l h
    have h' := congrArg (fun z : (pair K k₀ m J).NewSimplex m ↦ z.val.val) h
    change (cell K k₀ m J j).app _ (topSimplex m) = (cell K k₀ m J l).app _ (topSimplex m) at h'
    rw [cell_app, cell_app] at h'
    have hb : (sheet J m j).app (op ⦋m⦌) (topSimplex m) ∉
        Set.range ((boundariesIn J m).app (op ⦋m⦌)) :=
      fun h ↦ stdSimplex.notMem_boundary m ((sheet_mem_range j _).1 h)
    have ht := eq_of_isPushout_of_notMem_range (degreePushout K k₀ m J m).flip hb h'
    let A := fun _ : J ↦ (simplexDiskPair.{u} m).right
    have ht' := congrArg (fun z ↦ (degreeSigmaIso A m).hom z) ht
    have hlabels : (⟨j, topSimplex m⟩ : Σ _ : J, (Δ[m] : SSet.{u}) _⦋m⦌) =
        ⟨l, topSimplex m⟩ :=
      (degreeSigmaIso_ι A m j (topSimplex m)).symm.trans
        (ht'.trans (degreeSigmaIso_ι A m l (topSimplex m)))
    exact congrArg Sigma.fst hlabels
  · intro z
    have hz := fun h ↦ z.property ((SSetPair.mem_range_nonDegenerateIn_iff _ _).2 h)
    obtain ⟨j, x, hx, hy⟩ := cell_app_exists K k₀ m J z.val.val hz
    have ht := eq_topSimplex hy
    subst x
    exact ⟨j, Subtype.ext (Subtype.ext hx)⟩

@[simp]
theorem cellNewSimplexEquiv_apply (j : J) :
    cellNewSimplexEquiv K k₀ m J j = cellNewSimplex K k₀ m J j := by
  unfold cellNewSimplexEquiv
  rfl

theorem cellPair_top (j : J) :
    (cellPair K k₀ m J j).right.app (op ⦋m⦌) (diskNewSimplex m).val.val =
      (cellNewSimplex K k₀ m J j).val.val := by
  have hd : (diskNewSimplex.{u} m).val.val = topSimplex m := by
    have hz : (diskNewSimplex.{u} m).val.val ∈ (Δ[m] : SSet.{u}).nonDegenerate m :=
      (diskNewSimplex.{u} m).val.property
    rwa [stdSimplex.nonDegenerate_top_dim] at hz
  rw [hd]
  rfl

end NewSimplices

section CoverAndLiftedCells

variable {G : Type u} [Group G]
variable (K : SSet.{u}) (k₀ : K _⦋0⦌) (m : ℕ) (J : Type u)

/-- For any `f : K ⟶ X` and classifying map `α : X ⟶ BG G`, the induced classifying map on
`nullCellStabilization K k₀ m J` factors through the collapse retraction `retraction`. -/
@[reassoc]
theorem extend_comp_classifyingMap {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G) :
    extend K k₀ m J f ≫ α = retraction K k₀ m J ≫ (f ≫ α) :=
  Category.assoc _ _ _

/-- Restricting the induced classifying map along `inclusion` recovers `f ≫ α`. -/
@[reassoc]
theorem inclusion_comp_extend_classifyingMap {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G) :
    inclusion K k₀ m J ≫ (extend K k₀ m J f ≫ α) = f ≫ α := by
  rw [← Category.assoc, inclusion_comp_extend]

/-- Pulling the null-cell pushout back along any classifying map `α' : K' ⟶ BG G` yields a
pushout of simplicial covers. -/
theorem liftedPushout (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    let a := nullBoundaryMap K k₀ m J
    let b := boundariesIn J m
    let l := inclusion K k₀ m J
    let r := sheetsIn K k₀ m J
    let A := Over.mk ((a ≫ l) ≫ α')
    let B := Over.mk (l ≫ α')
    let C := Over.mk (r ≫ α')
    let D := Over.mk α'
    let aOver : A ⟶ B := Over.homMk a (Category.assoc _ _ _).symm
    let bOver : A ⟶ C := Over.homMk b (by
      change b ≫ r ≫ α' = (a ≫ l) ≫ α'
      rw [← Category.assoc, pushout.condition])
    let lOver : B ⟶ D := Over.homMk l rfl
    let rOver : C ⟶ D := Over.homMk r rfl
    IsPushout ((simplicialCover.overFunctor G).map aOver)
      ((simplicialCover.overFunctor G).map bOver)
      ((simplicialCover.overFunctor G).map lOver)
      ((simplicialCover.overFunctor G).map rOver) := by
  dsimp only
  apply IsPushout.map
  exact IsPushout.of_map_of_faithful (Over.forget (BG G)) (isPushout K k₀ m J)

private def coveredNewSimplexEquiv (P : SSetPair.{u}) (α' : P.right ⟶ BG G) (k : ℕ) :
    (coveredAttachmentPair P α').NewSimplex k ≃ P.NewSimplex k × G where
  toFun x :=
    let y : P.right.nonDegenerate k :=
      ⟨x.val.val.1, (simplicialCover.mem_nonDegenerate_iff α' x.val.val).1 x.val.property⟩
    (⟨y, fun h ↦ x.property ((SSetPair.mem_range_nonDegenerateIn_iff _ _).2 (by
      obtain ⟨z, hz⟩ := (SSetPair.mem_range_nonDegenerateIn_iff P y).1 h
      exact ⟨(z, x.val.val.2), Prod.ext hz rfl⟩))⟩, x.val.val.2)
  invFun x :=
    let y : (coveredAttachmentPair P α').right.nonDegenerate k :=
      ⟨(x.1.val.val, x.2), (simplicialCover.mem_nonDegenerate_iff α' _).2 x.1.val.property⟩
    ⟨y, fun h ↦ x.1.property ((SSetPair.mem_range_nonDegenerateIn_iff P _).2 (by
      obtain ⟨z, hz⟩ := (SSetPair.mem_range_nonDegenerateIn_iff _ y).1 h
      exact ⟨z.1, congrArg Prod.fst hz⟩))⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.eta _))
  right_inv x := Prod.ext (Subtype.ext (Subtype.ext rfl)) rfl

/-- The lifted new top `m`-simplices in the simplicial `G`-cover are indexed by `J × G`. -/
def liftedCellNewSimplexEquiv (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    J × G ≃ (coveredAttachmentPair (pair K k₀ m J) α').NewSimplex m :=
  (Equiv.prodCongr (cellNewSimplexEquiv K k₀ m J) (Equiv.refl G)).trans
    (coveredNewSimplexEquiv (pair K k₀ m J) α' m).symm

@[simp]
theorem liftedCellNewSimplexEquiv_val (α' : nullCellStabilization K k₀ m J ⟶ BG G)
    (j : J) (g : G) :
    (liftedCellNewSimplexEquiv K k₀ m J α' (j, g)).val.val =
      ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), g) := by
  change (((cellNewSimplexEquiv K k₀ m J) j).val.val, g) = _
  rw [cellNewSimplexEquiv_apply]
  rfl

/-- Outside degree `m`, every nondegenerate simplex of the lifted cover lies in the cover
of `K`. -/
theorem isEmpty_liftedCellNewSimplex (α' : nullCellStabilization K k₀ m J ⟶ BG G)
    (k : ℕ) (hk : k ≠ m) :
    IsEmpty ((coveredAttachmentPair (pair K k₀ m J) α').NewSimplex k) :=
  ⟨fun x ↦ (isEmpty_newSimplex K k₀ m J k hk).false
    (coveredNewSimplexEquiv (pair K k₀ m J) α' k x).1⟩

/-- Left deck translation acts on the lifted attached `m`-cells by left multiplication on the
deck label. -/
theorem liftedCellNewSimplex_mulLeft (α' : nullCellStabilization K k₀ m J ⟶ BG G)
    (j : J) (g h : G) :
    (simplicialCover.mulLeft α' h).app (op ⦋m⦌)
        (liftedCellNewSimplexEquiv K k₀ m J α' (j, g)).val.val =
      (liftedCellNewSimplexEquiv K k₀ m J α' (j, h * g)).val.val := by
  simp only [liftedCellNewSimplexEquiv_val]
  rfl

/-- The lifted inclusion `simplicialCover β ⟶ simplicialCover (retraction ≫ β)` over `BG G`. -/
@[expose] def coverInclusion (β : K ⟶ BG G) :
    simplicialCover β ⟶ simplicialCover (retraction K k₀ m J ≫ β) where
  app n := TypeCat.ofHom fun p ↦ ((inclusion K k₀ m J).app n p.1, p.2)
  naturality n k θ := by
    ext ⟨σ, g⟩
    apply Prod.ext
    · exact ConcreteCategory.congr_hom ((inclusion K k₀ m J).naturality θ) σ
    · change g * (simplexOriginEdge β σ (θ.unop.toOrderHom 0))⁻¹ =
        g * (simplexOriginEdge (retraction K k₀ m J ≫ β)
          ((inclusion K k₀ m J).app n σ) (θ.unop.toOrderHom 0))⁻¹
      have h := congrArg (fun φ : K ⟶ BG G ↦ simplexOriginEdge φ σ (θ.unop.toOrderHom 0))
        (inclusion_comp_retraction_assoc K k₀ m J β)
      exact congrArg (fun x ↦ g * x⁻¹) h.symm

/-- The lifted collapse retraction `simplicialCover (retraction ≫ β) ⟶ simplicialCover β`. -/
def coverRetraction (β : K ⟶ BG G) :
    simplicialCover (retraction K k₀ m J ≫ β) ⟶ simplicialCover β :=
  simplicialCover.map (retraction K k₀ m J) β

@[reassoc (attr := simp)]
theorem coverInclusion_comp_coverRetraction (β : K ⟶ BG G) :
    coverInclusion K k₀ m J β ≫ coverRetraction K k₀ m J β = 𝟙 (simplicialCover β) := by
  ext n ⟨σ, g⟩
  apply Prod.ext
  · change (retraction K k₀ m J).app n ((inclusion K k₀ m J).app n σ) = σ
    exact ConcreteCategory.congr_hom
      (congrArg (fun φ : K ⟶ K ↦ φ.app n) (inclusion_comp_retraction K k₀ m J)) σ
  · rfl

/-- On simplices, the cover map induced by `extend f` agrees with `coverRetraction` followed by
`simplicialCover.map f α`. -/
theorem coverExtend_app {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G)
    (n : SimplexCategoryᵒᵖ) (p : (nullCellStabilization K k₀ m J).obj n × G) :
    (simplicialCover.map (extend K k₀ m J f) α).app n p =
      (coverRetraction K k₀ m J (f ≫ α) ≫ simplicialCover.map f α).app n p := by
  rw [extend, coverRetraction]
  rfl

end CoverAndLiftedCells

section CoverNormalizedChainComplex

variable {G : Type u} [Group G]

private abbrev GroupRing (G : Type u) [Group G] := MonoidAlgebra ℤ G

/-- Transport `coverNormalizedChainComplex` along an equality of classifying maps. -/
def coverNormalizedCast {S : SSet.{u}} {α₁ α₂ : S ⟶ BG G} (h : α₁ = α₂) :
    coverNormalizedChainComplex α₁ ≅ coverNormalizedChainComplex α₂ :=
  eqToIso (congrArg coverNormalizedChainComplex h)

@[simp]
theorem coverNormalizedCast_hom_simplex {S : SSet.{u}} {α₁ α₂ : S ⟶ BG G}
    (h : α₁ = α₂) {k : ℕ} (x : S _⦋k⦌) (g : G) (a : ℤ) :
    (coverNormalizedCast h).hom.f k (coverNormalizedSimplex α₁ (x, g) a) =
      coverNormalizedSimplex α₂ (x, g) a := by
  subst h
  rfl

/-- The free `ℤ[G]`-module stalk chain complex supported in degree `m`, with basis `J`. -/
abbrev freeStalk (G : Type u) [Group G] (J : Type u) (m : ℕ) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  (HomologicalComplex.single (ModuleCat.{u} (MonoidAlgebra ℤ G)) (ComplexShape.down ℕ) m).obj
    ((ModuleCat.free (MonoidAlgebra ℤ G)).obj J)

/-- The `j`-th standard generator of `freeStalk G J m` in degree `m`. -/
def freeStalkGenerator (G : Type u) [Group G] {J : Type u} (m : ℕ) (j : J) :
    (freeStalk G J m).X m :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) m
    ((ModuleCat.free (MonoidAlgebra ℤ G)).obj J)).inv (ModuleCat.freeMk j)

private theorem degreeEquiv_symm_single_one {S : SSet.{u}} (α : S ⟶ BG G)
    (k : ℕ) (x : S.nonDegenerate k) :
    (coverNormalizedChainComplex_degreeEquiv α k).symm (Finsupp.single x 1) =
      coverNormalizedSimplex α (x.val, (1 : G)) 1 := by
  apply (coverNormalizedChainComplex_degreeEquiv α k).injective
  rw [LinearEquiv.apply_symm_apply, coverNormalizedChainComplex_degreeEquiv_ι,
    ← MonoidAlgebra.one_def]

private theorem coverNormalized_degree_hom_ext {S : SSet.{u}} (α : S ⟶ BG G) (k : ℕ)
    {M : ModuleCat.{u} (GroupRing G)} {φ ψ : (coverNormalizedChainComplex α).X k ⟶ M}
    (h : ∀ x : S.nonDegenerate k,
      φ (coverNormalizedSimplex α (x.val, (1 : G)) 1) =
        ψ (coverNormalizedSimplex α (x.val, (1 : G)) 1)) :
    φ = ψ := by
  let e := (coverNormalizedChainComplex_degreeEquiv α k).toModuleIso
  apply (cancel_epi e.inv).1
  apply ModuleCat.free_hom_ext
  intro x
  change φ ((coverNormalizedChainComplex_degreeEquiv α k).symm (Finsupp.single x 1)) =
    ψ ((coverNormalizedChainComplex_degreeEquiv α k).symm (Finsupp.single x 1))
  rw [degreeEquiv_symm_single_one]
  exact h x

/-- Functoriality of `coverNormalizedChainComplexMap` on identities. -/
theorem coverNormalizedChainComplexMap_id {S : SSet.{u}} (α : S ⟶ BG G) :
    coverNormalizedChainComplexMap (𝟙 S) α =
      (coverNormalizedCast (Category.id_comp α)).hom := by
  apply HomologicalComplex.hom_ext
  intro k
  refine coverNormalized_degree_hom_ext (𝟙 S ≫ α) k fun x ↦ ?_
  rw [coverNormalizedChainComplexMap_simplex, coverNormalizedCast_hom_simplex]
  rfl

/-- Functoriality of `coverNormalizedChainComplexMap` on compositions. -/
theorem coverNormalizedChainComplexMap_comp {R S T : SSet.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (α : T ⟶ BG G) :
    coverNormalizedChainComplexMap (f ≫ g) α =
      (coverNormalizedCast (Category.assoc f g α)).hom ≫
        coverNormalizedChainComplexMap f (g ≫ α) ≫ coverNormalizedChainComplexMap g α := by
  apply HomologicalComplex.hom_ext
  intro k
  refine coverNormalized_degree_hom_ext ((f ≫ g) ≫ α) k fun x ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
    coverNormalizedChainComplexMap_simplex, coverNormalizedCast_hom_simplex]
  rfl

variable (K : SSet.{u}) (k₀ : K _⦋0⦌) (m : ℕ) (J : Type u)

/-- The relative normalized cover chain complex of `(K, nullCellStabilization K k₀ m J)`.
Definitionally equal to `coverNormalizedRelative (pair K k₀ m J) α'`. -/
abbrev coverRelative (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  cokernel (coverNormalizedChainComplexMap (inclusion K k₀ m J) α')

/-- There are no relative normalized cover chains outside degree `m`. -/
theorem isZero_coverRelativeChains (α' : nullCellStabilization K k₀ m J ⟶ BG G)
    (k : ℕ) (hk : k ≠ m) :
    IsZero ((coverRelative K k₀ m J α').X k) := by
  have h : IsZero ((ModuleCat.free (GroupRing G)).obj ((pair K k₀ m J).NewSimplex k)) := by
    rw [IsZero.iff_id_eq_zero]
    exact ModuleCat.free_hom_ext fun x : (pair K k₀ m J).NewSimplex k ↦
      False.elim ((isEmpty_newSimplex K k₀ m J k hk).false x)
  exact h.of_iso (coverNormalizedRelativeXIso (pair K k₀ m J) α' k)

/-- Every differential on the relative normalized cover chain complex vanishes. -/
theorem coverRelative_d_eq_zero (α' : nullCellStabilization K k₀ m J ⟶ BG G) (i j : ℕ) :
    (coverRelative K k₀ m J α').d i j = 0 := by
  by_cases hi : i = m
  · subst i
    by_cases hj : j = m
    · subst j
      exact (coverRelative K k₀ m J α').shape m m (by simp)
    · exact (isZero_coverRelativeChains K k₀ m J α' j hj).eq_of_tgt _ _
  · exact (isZero_coverRelativeChains K k₀ m J α' i hi).eq_of_src _ _

/-- The quotient projection from `C_*(K̃')` to the relative normalized cover chain complex. -/
abbrev coverRelativeπ (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    coverNormalizedChainComplex α' ⟶ coverRelative K k₀ m J α' :=
  cokernel.π (coverNormalizedChainComplexMap (inclusion K k₀ m J) α')

private def projDegreeM (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    (coverNormalizedChainComplex α').X m ⟶ (ModuleCat.free (GroupRing G)).obj J := by
  classical
  let e := (coverNormalizedChainComplex_degreeEquiv α' m).toModuleIso
  let q : (ModuleCat.free (GroupRing G)).obj ((nullCellStabilization K k₀ m J).nonDegenerate m) ⟶
      (ModuleCat.free (GroupRing G)).obj J :=
    ModuleCat.freeDesc (TypeCat.ofHom fun x ↦
      if h : x ∈ Set.range ((pair K k₀ m J).nonDegenerateIn m) then 0
      else ModuleCat.freeMk ((cellNewSimplexEquiv K k₀ m J).symm ⟨x, h⟩))
  exact e.hom ≫ q

private theorem projDegreeM_simplex (α' : nullCellStabilization K k₀ m J ⟶ BG G)
    (x : (nullCellStabilization K k₀ m J).nonDegenerate m) :
    projDegreeM K k₀ m J α' (coverNormalizedSimplex α' (x.val, (1 : G)) 1) =
      (by classical
        exact if h : x ∈ Set.range ((pair K k₀ m J).nonDegenerateIn m) then 0
          else ModuleCat.freeMk ((cellNewSimplexEquiv K k₀ m J).symm ⟨x, h⟩)) := by
  classical
  dsimp only [projDegreeM, ModuleCat.comp_apply]
  change ModuleCat.freeDesc _
      (coverNormalizedChainComplex_degreeEquiv α' m
        (coverNormalizedSimplex α' (x.val, (1 : G)) 1)) = _
  rw [coverNormalizedChainComplex_degreeEquiv_ι, ← MonoidAlgebra.one_def]
  exact ModuleCat.freeDesc_apply _ x

private theorem projDegreeM_attached (α' : nullCellStabilization K k₀ m J ⟶ BG G) (j : J) :
    projDegreeM K k₀ m J α'
        (coverNormalizedSimplex α' ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1) =
      ModuleCat.freeMk j := by
  classical
  let x : (nullCellStabilization K k₀ m J).nonDegenerate m := (cellNewSimplex K k₀ m J j).val
  have hx : x ∉ Set.range ((pair K k₀ m J).nonDegenerateIn m) := (cellNewSimplex K k₀ m J j).property
  change projDegreeM K k₀ m J α' (coverNormalizedSimplex α' (x.val, (1 : G)) 1) = _
  rw [projDegreeM_simplex, dite_eq_right hx]
  have hsub : (⟨x, hx⟩ : (pair K k₀ m J).NewSimplex m) = cellNewSimplexEquiv K k₀ m J j := rfl
  rw [hsub, Equiv.symm_apply_apply]

private theorem pairIn_comp_projDegreeM (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    (coverNormalizedChainComplexMap (inclusion K k₀ m J) α').f m ≫
        projDegreeM K k₀ m J α' = 0 := by
  classical
  refine coverNormalized_degree_hom_ext (inclusion K k₀ m J ≫ α') m fun y ↦ ?_
  rw [ModuleCat.comp_apply, coverNormalizedChainComplexMap_simplex]
  let x : (nullCellStabilization K k₀ m J).nonDegenerate m :=
    ⟨(inclusion K k₀ m J).app (op ⦋m⦌) y.val,
      (SSet.nonDegenerate_iff_of_mono (inclusion K k₀ m J) _).2 y.property⟩
  have hx : x ∈ Set.range ((pair K k₀ m J).nonDegenerateIn m) :=
    (SSetPair.mem_range_nonDegenerateIn_iff (pair K k₀ m J) x).2 ⟨y.val, rfl⟩
  change projDegreeM K k₀ m J α' (coverNormalizedSimplex α' (x.val, (1 : G)) 1) = 0
  rw [projDegreeM_simplex, dite_eq_left hx]

private theorem epi_pairIn_succ (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    Epi ((coverNormalizedChainComplexMap (inclusion K k₀ m J) α').f (m + 1)) := by
  refine (ModuleCat.epi_iff_surjective _).2 fun z ↦ ?_
  let φ := (coverNormalizedChainComplexMap (inclusion K k₀ m J) α').f (m + 1)
  have hmem : z ∈ LinearMap.range φ.hom := by
    let e := coverNormalizedChainComplex_degreeEquiv α' (m + 1)
    rw [← e.symm_apply_apply z]
    induction e z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single x r =>
      have hne : x ∈ Set.range ((pair K k₀ m J).nonDegenerateIn (m + 1)) := by
        by_contra hx
        exact (isEmpty_newSimplex K k₀ m J (m + 1) (Nat.succ_ne_self m)).false ⟨x, hx⟩
      obtain ⟨y0, hy0⟩ := (SSetPair.mem_range_nonDegenerateIn_iff (pair K k₀ m J) x).1 hne
      let y1 : K _⦋m + 1⦌ := y0
      rw [show Finsupp.single x r = r • Finsupp.single x 1 by simp [Finsupp.smul_single],
        map_smul]
      refine Submodule.smul_mem _ r ⟨coverNormalizedSimplex (inclusion K k₀ m J ≫ α')
        (y1, (1 : G)) 1, ?_⟩
      change (coverNormalizedChainComplexMap (inclusion K k₀ m J) α').f (m + 1)
          (coverNormalizedSimplex (inclusion K k₀ m J ≫ α') (y1, (1 : G)) 1) =
        e.symm (Finsupp.single x 1)
      rw [coverNormalizedChainComplexMap_simplex, degreeEquiv_symm_single_one]
      have hy' : (inclusion K k₀ m J).app (op ⦋m + 1⦌) y1 = x.val := hy0
      rw [hy']
  exact hmem

private def projToFreeStalk (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    coverNormalizedChainComplex α' ⟶ freeStalk G J m :=
  HomologicalComplex.mkHomToSingle (projDegreeM K k₀ m J α') fun i hi ↦ by
    obtain rfl : i = m + 1 := by simpa using hi.symm
    have := epi_pairIn_succ K k₀ m J α'
    apply (cancel_epi ((coverNormalizedChainComplexMap (inclusion K k₀ m J) α').f (m + 1))).1
    rw [comp_zero, ← Category.assoc,
      (coverNormalizedChainComplexMap (inclusion K k₀ m J) α').comm (m + 1) m,
      Category.assoc, pairIn_comp_projDegreeM, comp_zero]

private def coverRelativeToFreeStalk (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    coverRelative K k₀ m J α' ⟶ freeStalk G J m :=
  cokernel.desc (coverNormalizedChainComplexMap (inclusion K k₀ m J) α')
    (projToFreeStalk K k₀ m J α') (by
      apply HomologicalComplex.to_single_hom_ext
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, projToFreeStalk,
        HomologicalComplex.mkHomToSingle_f, ← Category.assoc, pairIn_comp_projDegreeM, zero_comp])

private def freeStalkToCoverRelative (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    freeStalk G J m ⟶ coverRelative K k₀ m J α' :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.freeDesc (TypeCat.ofHom fun j : J ↦
      (coverRelativeπ K k₀ m J α').f m
        (coverNormalizedSimplex α' ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1)))
    (fun k _ ↦ by rw [coverRelative_d_eq_zero, comp_zero])

/-- The relative normalized cover chain complex of `(nullCellStabilization K k₀ m J, K)` is
isomorphic as a `ℤ[G]`-module chain complex to the free degree-`m` stalk on `J`. -/
def coverRelativeIsoFreeStalk (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    coverRelative K k₀ m J α' ≅ freeStalk G J m where
  hom := coverRelativeToFreeStalk K k₀ m J α'
  inv := freeStalkToCoverRelative K k₀ m J α'
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro k
    by_cases hk : k = m
    · subst k
      have hπ : coverRelativeπ K k₀ m J α' ≫
          (coverRelativeToFreeStalk K k₀ m J α' ≫ freeStalkToCoverRelative K k₀ m J α') =
          coverRelativeπ K k₀ m J α' ≫ 𝟙 _ := by
        apply HomologicalComplex.hom_ext
        intro d
        by_cases hd : d = m
        · subst d
          refine coverNormalized_degree_hom_ext α' m fun x ↦ ?_
          rw [Category.comp_id]
          change (freeStalkToCoverRelative K k₀ m J α').f m
              (((coverRelativeπ K k₀ m J α' ≫ coverRelativeToFreeStalk K k₀ m J α').f m)
                (coverNormalizedSimplex α' (x.val, (1 : G)) 1)) =
              (coverRelativeπ K k₀ m J α').f m (coverNormalizedSimplex α' (x.val, (1 : G)) 1)
          rw [coverRelativeToFreeStalk, cokernel.π_desc, projToFreeStalk,
            HomologicalComplex.mkHomToSingle_f, ModuleCat.comp_apply, projDegreeM_simplex]
          classical
          by_cases hx : x ∈ Set.range ((pair K k₀ m J).nonDegenerateIn m)
          · rw [dite_eq_left hx, map_zero, map_zero]
            obtain ⟨y0, hy0⟩ := (SSetPair.mem_range_nonDegenerateIn_iff (pair K k₀ m J) x).1 hx
            let y1 : K _⦋m⦌ := y0
            have hcond : ((coverNormalizedChainComplexMap (inclusion K k₀ m J) α' ≫
                coverRelativeπ K k₀ m J α').f m)
                (coverNormalizedSimplex (inclusion K k₀ m J ≫ α') (y1, (1 : G)) 1) = 0 := by
              rw [cokernel.condition]
              rfl
            rw [HomologicalComplex.comp_f, ModuleCat.comp_apply,
              coverNormalizedChainComplexMap_simplex] at hcond
            have hy' : (inclusion K k₀ m J).app (op ⦋m⦌) y1 = x.val := hy0
            rw [hy'] at hcond
            exact hcond.symm
          · rw [dite_eq_right hx, freeStalkToCoverRelative, HomologicalComplex.mkHomFromSingle_f,
              ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.freeDesc_apply,
              TypeCat.ofHom_apply]
            have hcell : (cell K k₀ m J ((cellNewSimplexEquiv K k₀ m J).symm ⟨x, hx⟩)).app
                (op ⦋m⦌) (topSimplex m) = x.val := by
              have h := Equiv.apply_symm_apply (cellNewSimplexEquiv K k₀ m J) ⟨x, hx⟩
              rw [cellNewSimplexEquiv_apply] at h
              exact congrArg (fun z : (pair K k₀ m J).NewSimplex m ↦ z.val.val) h
            rw [hcell]
        · exact (isZero_coverRelativeChains K k₀ m J α' d hd).eq_of_tgt _ _
      have hcancel : coverRelativeToFreeStalk K k₀ m J α' ≫
          freeStalkToCoverRelative K k₀ m J α' = 𝟙 _ :=
        (cancel_epi (coverRelativeπ K k₀ m J α')).1 hπ
      exact congrArg (fun φ : coverRelative K k₀ m J α' ⟶ _ ↦ φ.f m) hcancel
    · exact (isZero_coverRelativeChains K k₀ m J α' k hk).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.from_single_hom_ext
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) m
      ((ModuleCat.free (GroupRing G)).obj J)
    apply (cancel_epi e.inv).1
    apply ModuleCat.free_hom_ext
    intro j
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id]
    change (coverRelativeToFreeStalk K k₀ m J α').f m
        ((freeStalkToCoverRelative K k₀ m J α').f m (freeStalkGenerator G m j)) =
      freeStalkGenerator G m j
    rw [freeStalkToCoverRelative, HomologicalComplex.mkHomFromSingle_f, ModuleCat.comp_apply]
    change (coverRelativeToFreeStalk K k₀ m J α').f m
        (ModuleCat.freeDesc _ (e.hom (e.inv (ModuleCat.freeMk j)))) = _
    rw [Iso.inv_hom_id_apply, ModuleCat.freeDesc_apply, TypeCat.ofHom_apply]
    change ((coverRelativeπ K k₀ m J α' ≫ coverRelativeToFreeStalk K k₀ m J α').f m)
        (coverNormalizedSimplex α' ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1) = _
    rw [coverRelativeToFreeStalk, cokernel.π_desc, projToFreeStalk,
      HomologicalComplex.mkHomToSingle_f, ModuleCat.comp_apply, projDegreeM_attached]
    rfl

@[simp]
theorem coverRelativeIsoFreeStalk_inv_generator
    (α' : nullCellStabilization K k₀ m J ⟶ BG G) (j : J) :
    (coverRelativeIsoFreeStalk K k₀ m J α').inv.f m (freeStalkGenerator G m j) =
      (coverRelativeπ K k₀ m J α').f m
        (coverNormalizedSimplex α' ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1) := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) m
    ((ModuleCat.free (GroupRing G)).obj J)
  change (freeStalkToCoverRelative K k₀ m J α').f m (freeStalkGenerator G m j) = _
  rw [freeStalkToCoverRelative, HomologicalComplex.mkHomFromSingle_f, ModuleCat.comp_apply]
  change ModuleCat.freeDesc _ (e.hom (e.inv (ModuleCat.freeMk j))) = _
  rw [Iso.inv_hom_id_apply, ModuleCat.freeDesc_apply, TypeCat.ofHom_apply]

@[simp]
theorem coverRelativeIsoFreeStalk_hom_generator
    (α' : nullCellStabilization K k₀ m J ⟶ BG G) (j : J) :
    (coverRelativeIsoFreeStalk K k₀ m J α').hom.f m
        ((coverRelativeπ K k₀ m J α').f m
          (coverNormalizedSimplex α' ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1)) =
      freeStalkGenerator G m j := by
  rw [← coverRelativeIsoFreeStalk_inv_generator K k₀ m J α' j, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, ModuleCat.id_apply]

/-- Relative cover homology vanishes outside degree `m`. -/
theorem isZero_coverRelativeHomology (α' : nullCellStabilization K k₀ m J ⟶ BG G)
    (k : ℕ) (hk : k ≠ m) :
    IsZero ((coverRelative K k₀ m J α').homology k) :=
  (exactAt_iff_isZero_homology _ _).1
    (.of_isZero (isZero_coverRelativeChains K k₀ m J α' k hk))

private def coverRelativeDegreeHomologyIso (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    (coverRelative K k₀ m J α').X m ≅ (coverRelative K k₀ m J α').homology m :=
  let C := coverRelative K k₀ m J α'
  (C.iCyclesIso m _ rfl (coverRelative_d_eq_zero K k₀ m J α' _ _)).symm ≪≫
    C.isoHomologyπ _ m rfl (coverRelative_d_eq_zero K k₀ m J α' _ _)

/-- The relative cover homology class of the `j`-th attached `m`-cell with deck label `1`. -/
def coverRelativeCellClass (α' : nullCellStabilization K k₀ m J ⟶ BG G) (j : J) :
    (coverRelative K k₀ m J α').homology m :=
  (coverRelativeDegreeHomologyIso K k₀ m J α').hom
    (coverNormalizedRelativeGenerator (pair K k₀ m J) α' (cellNewSimplex K k₀ m J j))

/-- The relative cover homology in degree `m` is free over `ℤ[G]` with basis given by the
attached `m`-cells with deck label `1`. -/
theorem exists_basis_coverRelativeHomology (α' : nullCellStabilization K k₀ m J ⟶ BG G) :
    ∃ basis : Module.Basis J (MonoidAlgebra ℤ G) ((coverRelative K k₀ m J α').homology m),
      ∀ j, basis j = coverRelativeCellClass K k₀ m J α' j := by
  classical
  let P := pair K k₀ m J
  let e := coverNormalizedRelativeXIso P α' m
  let h := coverRelativeDegreeHomologyIso K k₀ m J α'
  let s : (J →₀ MonoidAlgebra ℤ G) ≃ₗ[MonoidAlgebra ℤ G]
      (P.NewSimplex m →₀ MonoidAlgebra ℤ G) :=
    Finsupp.domLCongr (cellNewSimplexEquiv K k₀ m J)
  refine ⟨Finsupp.basisSingleOne.map (s.trans (e.symm ≪≫ h).toLinearEquiv), fun j ↦ ?_⟩
  rw [Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  change h.hom (e.inv (s (Finsupp.single j 1))) = _
  have hs : s (Finsupp.single j 1) = ModuleCat.freeMk (cellNewSimplex K k₀ m J j) := by
    change s (Finsupp.single j 1) = Finsupp.single (cellNewSimplex K k₀ m J j) 1
    dsimp only [s]
    rw [Finsupp.domLCongr_single, cellNewSimplexEquiv_apply]
  rw [hs, ← coverNormalizedRelativeGenerator_XIso P α' (cellNewSimplex K k₀ m J j)]
  exact congrArg h.hom (e.toLinearEquiv.symm_apply_apply _)

/-- The `ℤ[G]`-linear chain map induced by `inclusion : K ⟶ nullCellStabilization K k₀ m J`
for a classifying map factoring through `retraction`. -/
def coverNormalizedInclusion (β : K ⟶ BG G) :
    coverNormalizedChainComplex β ⟶ coverNormalizedChainComplex (retraction K k₀ m J ≫ β) :=
  (coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β).symm).hom ≫
    coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β)

/-- The `ℤ[G]`-linear chain map induced by `retraction : nullCellStabilization K k₀ m J ⟶ K`. -/
abbrev coverNormalizedRetraction (β : K ⟶ BG G) :
    coverNormalizedChainComplex (retraction K k₀ m J ≫ β) ⟶ coverNormalizedChainComplex β :=
  coverNormalizedChainComplexMap (retraction K k₀ m J) β

@[simp]
theorem coverNormalizedInclusion_simplex (β : K ⟶ BG G) {k : ℕ}
    (x : K _⦋k⦌) (g : G) (a : ℤ) :
    (coverNormalizedInclusion K k₀ m J β).f k (coverNormalizedSimplex β (x, g) a) =
      coverNormalizedSimplex (retraction K k₀ m J ≫ β)
        ((inclusion K k₀ m J).app (op ⦋k⦌) x, g) a := by
  simp only [coverNormalizedInclusion, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    coverNormalizedCast_hom_simplex, coverNormalizedChainComplexMap_simplex]

@[reassoc (attr := simp)]
theorem coverNormalizedInclusion_comp_retraction (β : K ⟶ BG G) :
    coverNormalizedInclusion K k₀ m J β ≫ coverNormalizedRetraction K k₀ m J β =
      𝟙 (coverNormalizedChainComplex β) := by
  apply HomologicalComplex.hom_ext
  intro k
  refine coverNormalized_degree_hom_ext β k fun x ↦ ?_
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.comp_apply,
    ModuleCat.id_apply, coverNormalizedInclusion_simplex, coverNormalizedChainComplexMap_simplex]
  congr 2
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ : K ⟶ K ↦ φ.app (op ⦋k⦌)) (inclusion_comp_retraction K k₀ m J)) x.val

private theorem pairInMap_comp_retraction (β : K ⟶ BG G) :
    coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) ≫
        coverNormalizedRetraction K k₀ m J β =
      (coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β)).hom := by
  apply HomologicalComplex.hom_ext
  intro k
  refine coverNormalized_degree_hom_ext (inclusion K k₀ m J ≫ retraction K k₀ m J ≫ β) k fun x ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, coverNormalizedChainComplexMap_simplex,
    coverNormalizedChainComplexMap_simplex, coverNormalizedCast_hom_simplex]
  congr 2
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ : K ⟶ K ↦ φ.app (op ⦋k⦌)) (inclusion_comp_retraction K k₀ m J)) x.val

private theorem pairInMap_comp_retraction_comp_inclusion (β : K ⟶ BG G) :
    coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) ≫
        (coverNormalizedRetraction K k₀ m J β ≫ coverNormalizedInclusion K k₀ m J β) =
      coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) := by
  have hid : (coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β)).hom ≫
      (coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β).symm).hom = 𝟙 _ := by
    simp [coverNormalizedCast]
  calc
    coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) ≫
        (coverNormalizedRetraction K k₀ m J β ≫ coverNormalizedInclusion K k₀ m J β)
      = (coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) ≫
          coverNormalizedRetraction K k₀ m J β) ≫ coverNormalizedInclusion K k₀ m J β := by
        rw [Category.assoc]
    _ = (coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β)).hom ≫
          ((coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β).symm).hom ≫
            coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β)) := by
        rw [pairInMap_comp_retraction, coverNormalizedInclusion]
    _ = ((coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β)).hom ≫
          (coverNormalizedCast (inclusion_comp_retraction_assoc K k₀ m J β).symm).hom) ≫
          coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) := by
        rw [Category.assoc]
    _ = coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β) := by
        rw [hid, Category.id_comp]

/-- The canonical chain-map section splitting the short exact sequence
`0 ⟶ C_*(K̃) ⟶ C_*(K̃') ⟶ C_*(K̃', K̃) ⟶ 0`. -/
def coverNormalizedSection (β : K ⟶ BG G) :
    coverRelative K k₀ m J (retraction K k₀ m J ≫ β) ⟶
      coverNormalizedChainComplex (retraction K k₀ m J ≫ β) :=
  cokernel.desc (coverNormalizedChainComplexMap (inclusion K k₀ m J) (retraction K k₀ m J ≫ β))
    (𝟙 _ - coverNormalizedRetraction K k₀ m J β ≫ coverNormalizedInclusion K k₀ m J β) (by
      rw [Preadditive.comp_sub, Category.comp_id,
        pairInMap_comp_retraction_comp_inclusion, sub_self])

@[reassoc (attr := simp)]
theorem coverNormalizedRelativeπ_comp_section (β : K ⟶ BG G) :
    coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β) ≫ coverNormalizedSection K k₀ m J β =
      𝟙 _ - coverNormalizedRetraction K k₀ m J β ≫ coverNormalizedInclusion K k₀ m J β :=
  cokernel.π_desc _ _ _

private theorem coverNormalizedInclusion_comp_relativeπ (β : K ⟶ BG G) :
    coverNormalizedInclusion K k₀ m J β ≫
        coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β) = 0 := by
  rw [coverNormalizedInclusion, Category.assoc, cokernel.condition, comp_zero]

@[reassoc (attr := simp)]
theorem coverNormalizedSection_comp_relativeπ (β : K ⟶ BG G) :
    coverNormalizedSection K k₀ m J β ≫
        coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β) =
      𝟙 (coverRelative K k₀ m J (retraction K k₀ m J ≫ β)) := by
  apply (cancel_epi (coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β))).1
  rw [Category.comp_id, ← Category.assoc, coverNormalizedRelativeπ_comp_section,
    Preadditive.sub_comp, Category.id_comp, Category.assoc,
    coverNormalizedInclusion_comp_relativeπ, comp_zero, sub_zero]

@[reassoc (attr := simp)]
theorem coverNormalizedSection_comp_retraction (β : K ⟶ BG G) :
    coverNormalizedSection K k₀ m J β ≫ coverNormalizedRetraction K k₀ m J β = 0 := by
  apply (cancel_epi (coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β))).1
  rw [comp_zero, ← Category.assoc, coverNormalizedRelativeπ_comp_section, Preadditive.sub_comp,
    Category.id_comp, Category.assoc, coverNormalizedInclusion_comp_retraction, Category.comp_id,
    sub_self]

/-- The projection from `C_*(K̃')` onto the free degree-`m` stalk summand `freeStalk G J m`. -/
def freeStalkProjection (β : K ⟶ BG G) :
    coverNormalizedChainComplex (retraction K k₀ m J ≫ β) ⟶ freeStalk G J m :=
  coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β) ≫
    (coverRelativeIsoFreeStalk K k₀ m J (retraction K k₀ m J ≫ β)).hom

/-- The chain-map inclusion of the free degree-`m` stalk summand `freeStalk G J m` into
`C_*(K̃')`. -/
def freeStalkInclusion (β : K ⟶ BG G) :
    freeStalk G J m ⟶ coverNormalizedChainComplex (retraction K k₀ m J ≫ β) :=
  (coverRelativeIsoFreeStalk K k₀ m J (retraction K k₀ m J ≫ β)).inv ≫
    coverNormalizedSection K k₀ m J β

@[reassoc (attr := simp)]
theorem coverNormalizedInclusion_comp_freeStalkProjection (β : K ⟶ BG G) :
    coverNormalizedInclusion K k₀ m J β ≫ freeStalkProjection K k₀ m J β = 0 := by
  rw [freeStalkProjection, ← Category.assoc, coverNormalizedInclusion_comp_relativeπ, zero_comp]

@[reassoc (attr := simp)]
theorem freeStalkInclusion_comp_retraction (β : K ⟶ BG G) :
    freeStalkInclusion K k₀ m J β ≫ coverNormalizedRetraction K k₀ m J β = 0 := by
  rw [freeStalkInclusion, Category.assoc, coverNormalizedSection_comp_retraction, comp_zero]

@[reassoc (attr := simp)]
theorem freeStalkInclusion_comp_freeStalkProjection (β : K ⟶ BG G) :
    freeStalkInclusion K k₀ m J β ≫ freeStalkProjection K k₀ m J β = 𝟙 (freeStalk G J m) := by
  rw [freeStalkInclusion, freeStalkProjection, Category.assoc,
    coverNormalizedSection_comp_relativeπ_assoc, Iso.inv_hom_id]

theorem retraction_comp_inclusion_add_projection_comp_stalkInclusion (β : K ⟶ BG G) :
    coverNormalizedRetraction K k₀ m J β ≫ coverNormalizedInclusion K k₀ m J β +
      freeStalkProjection K k₀ m J β ≫ freeStalkInclusion K k₀ m J β = 𝟙 _ := by
  rw [freeStalkProjection, freeStalkInclusion, Category.assoc, Iso.hom_inv_id_assoc,
    coverNormalizedRelativeπ_comp_section, add_sub_cancel]

/-- **Main chain-complex splitting theorem:** for any classifying map `β : K ⟶ BG G`, the
equivariant normalized chain complex of the cover of `nullCellStabilization K k₀ m J` splits
as the direct sum of `coverNormalizedChainComplex β` and the free degree-`m` stalk on `J`. -/
def coverNormalizedChainComplexIsoBiprod (β : K ⟶ BG G) :
    coverNormalizedChainComplex (retraction K k₀ m J ≫ β) ≅
      coverNormalizedChainComplex β ⊞ freeStalk G J m where
  hom := biprod.lift (coverNormalizedRetraction K k₀ m J β) (freeStalkProjection K k₀ m J β)
  inv := biprod.desc (coverNormalizedInclusion K k₀ m J β) (freeStalkInclusion K k₀ m J β)
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact retraction_comp_inclusion_add_projection_comp_stalkInclusion K k₀ m J β
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp
    · apply biprod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem coverNormalizedInclusion_comp_isoBiprod_hom (β : K ⟶ BG G) :
    coverNormalizedInclusion K k₀ m J β ≫ (coverNormalizedChainComplexIsoBiprod K k₀ m J β).hom =
      biprod.inl := by
  apply biprod.hom_ext <;> simp [coverNormalizedChainComplexIsoBiprod]

@[reassoc (attr := simp)]
theorem freeStalkInclusion_comp_isoBiprod_hom (β : K ⟶ BG G) :
    freeStalkInclusion K k₀ m J β ≫ (coverNormalizedChainComplexIsoBiprod K k₀ m J β).hom =
      biprod.inr := by
  apply biprod.hom_ext <;> simp [coverNormalizedChainComplexIsoBiprod]

@[reassoc (attr := simp)]
theorem isoBiprod_hom_comp_fst (β : K ⟶ BG G) :
    (coverNormalizedChainComplexIsoBiprod K k₀ m J β).hom ≫ biprod.fst =
      coverNormalizedRetraction K k₀ m J β := by
  simp [coverNormalizedChainComplexIsoBiprod]

@[reassoc (attr := simp)]
theorem isoBiprod_hom_comp_snd (β : K ⟶ BG G) :
    (coverNormalizedChainComplexIsoBiprod K k₀ m J β).hom ≫ biprod.snd =
      freeStalkProjection K k₀ m J β := by
  simp [coverNormalizedChainComplexIsoBiprod]

/-- The induced chain map of `extend f : K' ⟶ X` factors through `coverNormalizedRetraction`. -/
theorem coverNormalizedChainComplexMap_extend {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G) :
    coverNormalizedChainComplexMap (extend K k₀ m J f) α =
      (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α)).hom ≫
        coverNormalizedRetraction K k₀ m J (f ≫ α) ≫ coverNormalizedChainComplexMap f α :=
  coverNormalizedChainComplexMap_comp (retraction K k₀ m J) f α

/-- On the original summand `C_*(K̃)`, the chain map induced by `extend f` recovers `f_*`. -/
@[reassoc (attr := simp)]
theorem coverNormalizedInclusion_comp_extendMap {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G) :
    coverNormalizedInclusion K k₀ m J (f ≫ α) ≫
        (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α).symm).hom ≫
        coverNormalizedChainComplexMap (extend K k₀ m J f) α =
      coverNormalizedChainComplexMap f α := by
  rw [coverNormalizedChainComplexMap_extend, ← Category.assoc, ← Category.assoc]
  have hid : (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α).symm).hom ≫
      (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α)).hom = 𝟙 _ := by
    simp [coverNormalizedCast]
  rw [Category.assoc (coverNormalizedInclusion K k₀ m J (f ≫ α)), hid, Category.comp_id,
    coverNormalizedInclusion_comp_retraction_assoc]

/-- On the added free degree-`m` stalk summand, the chain map induced by `extend f` vanishes. -/
@[reassoc (attr := simp)]
theorem freeStalkInclusion_comp_extendMap {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G) :
    freeStalkInclusion K k₀ m J (f ≫ α) ≫
        (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α).symm).hom ≫
        coverNormalizedChainComplexMap (extend K k₀ m J f) α =
      0 := by
  rw [coverNormalizedChainComplexMap_extend, ← Category.assoc, ← Category.assoc]
  have hid : (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α).symm).hom ≫
      (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α)).hom = 𝟙 _ := by
    simp [coverNormalizedCast]
  rw [Category.assoc (freeStalkInclusion K k₀ m J (f ≫ α)), hid, Category.comp_id,
    freeStalkInclusion_comp_retraction_assoc, zero_comp]

/-- Under the splitting `C_*(K̃') ≅ C_*(K̃) ⊞ freeStalk G J m`, the chain map induced by
`extend f : K' ⟶ X` is `f_* ⊕ 0`. -/
theorem isoBiprod_inv_comp_extendMap {X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G) :
    (coverNormalizedChainComplexIsoBiprod K k₀ m J (f ≫ α)).inv ≫
        (coverNormalizedCast (extend_comp_classifyingMap K k₀ m J f α).symm).hom ≫
        coverNormalizedChainComplexMap (extend K k₀ m J f) α =
      biprod.desc (coverNormalizedChainComplexMap f α) 0 := by
  apply biprod.hom_ext'
  · simp [coverNormalizedChainComplexIsoBiprod]
  · simp [coverNormalizedChainComplexIsoBiprod]

/-- The lifted `m`-chain in `C_*(K̃')` corresponding to the `j`-th attached `m`-simplex with
deck label `1` and integer coefficient `1`. -/
def attachedCellChain (β : K ⟶ BG G) (j : J) :
    (coverNormalizedChainComplex (retraction K k₀ m J ≫ β)).X m :=
  coverNormalizedSimplex (retraction K k₀ m J ≫ β)
    ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1

/-- In the degree-`m` free `ℤ[G]`-module basis of nondegenerate base simplices,
`attachedCellChain` is the basis vector of `cellNewSimplex K k₀ m J j`. -/
theorem coverNormalizedChainComplex_degreeEquiv_attachedCellChain (β : K ⟶ BG G) (j : J) :
    coverNormalizedChainComplex_degreeEquiv (retraction K k₀ m J ≫ β) m
        (attachedCellChain K k₀ m J β j) =
      Finsupp.single (cellNewSimplex K k₀ m J j).val 1 := by
  let x : (nullCellStabilization K k₀ m J).nonDegenerate m := (cellNewSimplex K k₀ m J j).val
  have h := coverNormalizedChainComplex_degreeEquiv_ι (retraction K k₀ m J ≫ β) m x 1 1
  rw [← MonoidAlgebra.one_def] at h
  exact h

/-- Explicit formula for the free-stalk inclusion on the `j`-th standard generator (all `m`). -/
theorem freeStalkInclusion_generator (β : K ⟶ BG G) (j : J) :
    (freeStalkInclusion K k₀ m J β).f m (freeStalkGenerator G m j) =
      attachedCellChain K k₀ m J β j -
        (coverNormalizedInclusion K k₀ m J β).f m
          ((coverNormalizedRetraction K k₀ m J β).f m (attachedCellChain K k₀ m J β j)) := by
  have h1 : (freeStalkInclusion K k₀ m J β).f m (freeStalkGenerator G m j) =
      (coverNormalizedSection K k₀ m J β).f m
        ((coverRelativeIsoFreeStalk K k₀ m J (retraction K k₀ m J ≫ β)).inv.f m
          (freeStalkGenerator G m j)) := rfl
  rw [h1, coverRelativeIsoFreeStalk_inv_generator]
  change ((coverRelativeπ K k₀ m J (retraction K k₀ m J ≫ β) ≫
      coverNormalizedSection K k₀ m J β).f m) (attachedCellChain K k₀ m J β j) = _
  rw [coverNormalizedRelativeπ_comp_section]
  rfl

/-- When `1 ≤ m`, the collapse retraction kills every attached `m`-cell chain in the normalized
cover chain complex, because the constant map `Δ[m] ⟶ K` factors through `Δ[0]`. -/
theorem coverNormalizedRetraction_attachedCellChain (hm : 1 ≤ m) (β : K ⟶ BG G) (j : J) :
    (coverNormalizedRetraction K k₀ m J β).f m (attachedCellChain K k₀ m J β j) = 0 := by
  let pt : (Δ[0] : SSet.{u}) ⟶ K := SSet.const k₀
  let toPt : (simplexDiskPair.{u} m).right ⟶ Δ[0] := SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  let topM : (simplexDiskPair.{u} m).right _⦋m⦌ := topSimplex m
  have hfac : cell K k₀ m J j ≫ retraction K k₀ m J = toPt ≫ pt := by
    rw [cell_comp_retraction, SSet.comp_const]
  have hsub : Subsingleton ((coverNormalizedChainComplex (G := G) (pt ≫ β)).X m) :=
    coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (G := G) (pt ≫ β) 1 m hm
  have h1 := coverNormalizedChainComplexMap_comp (cell K k₀ m J j) (retraction K k₀ m J) β
  have h2 := coverNormalizedChainComplexMap_comp toPt pt β
  have hleft :
      (coverNormalizedChainComplexMap (cell K k₀ m J j ≫ retraction K k₀ m J) β).f m
        (coverNormalizedSimplex ((cell K k₀ m J j ≫ retraction K k₀ m J) ≫ β)
          (topM, (1 : G)) 1) =
      (coverNormalizedRetraction K k₀ m J β).f m (attachedCellChain K k₀ m J β j) := by
    rw [h1, HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      ModuleCat.comp_apply, coverNormalizedCast_hom_simplex, coverNormalizedChainComplexMap_simplex]
    rfl
  have hright :
      (coverNormalizedChainComplexMap (toPt ≫ pt) β).f m
        (coverNormalizedSimplex ((toPt ≫ pt) ≫ β) (topM, (1 : G)) 1) = 0 := by
    rw [h2, HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      ModuleCat.comp_apply, coverNormalizedCast_hom_simplex]
    have hz : (coverNormalizedChainComplexMap toPt (pt ≫ β)).f m
        (coverNormalizedSimplex (toPt ≫ pt ≫ β) (topM, (1 : G)) 1) = 0 :=
      Subsingleton.elim _ _
    rw [hz, map_zero]
  rw [← hleft]
  exact (by rw [hfac]; exact hright)

/-- **Explicit generator formula for `1 ≤ m` (in particular `m ≥ 2`):** the free degree-`m`
stalk inclusion sends the `j`-th basis generator literally to `attachedCellChain K k₀ m J β j`. -/
@[simp]
theorem freeStalkInclusion_generator_of_one_le (hm : 1 ≤ m) (β : K ⟶ BG G) (j : J) :
    (freeStalkInclusion K k₀ m J β).f m (freeStalkGenerator G m j) =
      attachedCellChain K k₀ m J β j := by
  rw [freeStalkInclusion_generator, coverNormalizedRetraction_attachedCellChain K k₀ m J hm β j,
    map_zero, sub_zero]

/-- For `1 ≤ m`, every attached `m`-cell chain is literally a cycle in `C_*(K̃')`. -/
theorem attachedCellChain_d_eq_zero (hm : 1 ≤ m) (β : K ⟶ BG G) (j : J) (k : ℕ) :
    (coverNormalizedChainComplex (retraction K k₀ m J ≫ β)).d m k
        (attachedCellChain K k₀ m J β j) = 0 := by
  rw [← freeStalkInclusion_generator_of_one_le K k₀ m J hm β j, ← ModuleCat.comp_apply,
    (freeStalkInclusion K k₀ m J β).comm m k, HomologicalComplex.single_obj_d, zero_comp]
  rfl

/-- For `1 ≤ m`, the chain map `extend f` kills every attached `m`-cell chain literally. -/
theorem extendMap_attachedCellChain (hm : 1 ≤ m) {X : SSet.{u}} (f : K ⟶ X)
    (α : X ⟶ BG G) (j : J) :
    (coverNormalizedChainComplexMap (extend K k₀ m J f) α).f m
        (coverNormalizedSimplex (extend K k₀ m J f ≫ α)
          ((cell K k₀ m J j).app (op ⦋m⦌) (topSimplex m), (1 : G)) 1) = 0 := by
  rw [coverNormalizedChainComplexMap_extend, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply, coverNormalizedCast_hom_simplex]
  change (coverNormalizedChainComplexMap f α).f m
      ((coverNormalizedRetraction K k₀ m J (f ≫ α)).f m
        (attachedCellChain K k₀ m J (f ≫ α) j)) = 0
  rw [coverNormalizedRetraction_attachedCellChain K k₀ m J hm (f ≫ α) j, map_zero]

/-- Outside degree `m`, the induced map on cover homology of `retraction ≫ inclusion` is the
identity, so `inclusion` induces an isomorphism on cover homology in all degrees `k ≠ m`. -/
theorem homologyMap_coverNormalizedRetraction_comp_inclusion_of_ne (β : K ⟶ BG G)
    (k : ℕ) (hk : k ≠ m) :
    homologyMap (coverNormalizedRetraction K k₀ m J β) k ≫
        homologyMap (coverNormalizedInclusion K k₀ m J β) k =
      𝟙 ((coverNormalizedChainComplex (retraction K k₀ m J ≫ β)).homology k) := by
  have hzero : IsZero ((freeStalk G J m).homology k) :=
    (exactAt_iff_isZero_homology _ _).1
      (.of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) m _ k hk))
  have hcomp : homologyMap (freeStalkProjection K k₀ m J β) k ≫
      homologyMap (freeStalkInclusion K k₀ m J β) k = 0 := by
    rw [hzero.eq_of_tgt (homologyMap (freeStalkProjection K k₀ m J β) k) 0, zero_comp]
  have hadd := congrArg (fun φ ↦ (homologyFunctor _ _ k).map φ)
    (retraction_comp_inclusion_add_projection_comp_stalkInclusion K k₀ m J β)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_add] at hadd
  change homologyMap (coverNormalizedRetraction K k₀ m J β ≫ coverNormalizedInclusion K k₀ m J β) k +
      homologyMap (freeStalkProjection K k₀ m J β ≫ freeStalkInclusion K k₀ m J β) k = _ at hadd
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, hcomp, add_zero] at hadd
  exact hadd

/-- Outside degree `m`, attaching null `m`-cells induces an isomorphism on `ℤ[G]`-module cover
homology (with inverse induced by the collapse retraction). -/
theorem isIso_homologyMap_coverNormalizedInclusion (β : K ⟶ BG G) (k : ℕ) (hk : k ≠ m) :
    IsIso (homologyMap (coverNormalizedInclusion K k₀ m J β) k) := by
  refine ⟨homologyMap (coverNormalizedRetraction K k₀ m J β) k, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp, coverNormalizedInclusion_comp_retraction,
      HomologicalComplex.homologyMap_id]
  · exact homologyMap_coverNormalizedRetraction_comp_inclusion_of_ne K k₀ m J β k hk

end CoverNormalizedChainComplex

end

end HigherToposTheory.NullCellStabilization

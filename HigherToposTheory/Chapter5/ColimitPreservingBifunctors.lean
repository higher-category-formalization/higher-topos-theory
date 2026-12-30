module

public import HigherToposTheory.Chapter1.ClosedSelfEnrichment
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Colimit-preserving bifunctors and `Fun^L(C, D)` as an internal mapping object

This module formalizes the internal mapping object identification of
[HTT Remark 5.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed p. 469, PDF p. 487):

> For a target ∞-category `D` admitting small colimits (in particular when `C`, `C'`, and `D`
> are presentable ∞-categories), the full subcategory `Fun^L(C, D) ⊆ Fun(C, D)` spanned by
> small-colimit-preserving functors is closed under small colimits in `Fun(C, D)` (which are
> computed pointwise in `D`), and currying identifies colimit-preserving functors
> `C' ⟶ Fun^L(C, D)` with bifunctors `C × C' ⟶ D` that preserve small colimits separately in
> each variable, yielding a simplicial isomorphism (and hence categorical equivalence)
> `Fun^L(C', Fun^L(C, D)) ≅ Fun^{L,L}(C × C', D)`.

All core constructions and theorems are first proved in full generality for an arbitrary
collection of diagram shapes `𝒦 : ObjectProperty SSet.{v}`, and then specialized to `u`-small
shapes (`PresheafAmbient.AdmitsSmallColimits.{u, v}` / `PresheafAmbient.PreservesSmallColimits.{u, v}`)
and to presentable ∞-categories (`IsPresentableQuasicategory.{u, v}`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.ColimitPreservingBifunctors

noncomputable section

/-! ### Section 1: Fixed-variable slices and separately colimit-preserving bifunctors -/

/-- The partial application `B(-, c') : C ⟶ D` of a bifunctor `B : C ⊗ C' ⟶ D` at a vertex
`c'` of `C'`. -/
@[expose]
def sliceLeft {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) (c' : C' _⦋0⦌) : C ⟶ D :=
  lift (𝟙 C) (SSet.const c') ≫ B

/-- The partial application `B(c, -) : C' ⟶ D` of a bifunctor `B : C ⊗ C' ⟶ D` at a vertex
`c` of `C`. -/
@[expose]
def sliceRight {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) (c : C _⦋0⦌) : C' ⟶ D :=
  lift (SSet.const c) (𝟙 C') ≫ B

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv {A B : SSet.{v}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
      fst A (Δ[0] : SSet.{v}) ≫ f := by
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have h1 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f) = e.inv ≫ curry' f := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Equiv.symm_apply_apply]
    rfl
  rw [h1, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
  congr 1

/-- Evaluating the uncurried bifunctor `uncurry F : C ⊗ C' ⟶ D` at a fixed vertex `c'` of `C'`
yields the functor `C ⟶ D` corresponding to the vertex `F(c')` of `Fun(C, D)`. -/
theorem sliceLeft_uncurry {C C' D : SSet.{v}} (F : C' ⟶ (ihom C).obj D) (c' : C' _⦋0⦌) :
    sliceLeft (uncurry F) c' = (functionSpaceVertexEquiv C D).symm (F.app (op ⦋0⦌) c') := by
  let f : C ⟶ D := (functionSpaceVertexEquiv C D).symm (F.app (op ⦋0⦌) c')
  have hf : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) c') =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C D f) := by
    dsimp only [f]
    rw [Equiv.apply_symm_apply]
  have hlift : lift (𝟙 C) (SSet.const c') =
      lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ (C ◁ SSet.yonedaEquiv.symm c') := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hF : SSet.yonedaEquiv.symm c' ≫ F = SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) c') := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change sliceLeft (uncurry F) c' = f
  rw [sliceLeft, hlift, Category.assoc, ← uncurry_natural_left, hF, hf,
    uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, lift_fst_assoc, Category.id_comp]

/-- Evaluating the uncurried bifunctor `uncurry F : C ⊗ C' ⟶ D` at a fixed vertex `c` of `C`
is composition of `F` with evaluation at `c`. -/
theorem sliceRight_uncurry {C C' D : SSet.{v}} (F : C' ⟶ (ihom C).obj D) (c : C _⦋0⦌) :
    sliceRight (uncurry F) c = F ≫ evalAtVertex c D :=
  (comp_evalAtVertex c F).symm

/-- Currying a bifunctor `B : C ⊗ C' ⟶ D` sends each vertex `c'` of `C'` to `sliceLeft B c'`. -/
theorem sliceLeft_curry {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) (c' : C' _⦋0⦌) :
    (functionSpaceVertexEquiv C D).symm ((curry B).app (op ⦋0⦌) c') = sliceLeft B c' := by
  rw [← sliceLeft_uncurry (curry B) c', uncurry_curry]

/-- Postcomposing `curry B` with evaluation at a vertex `c` of `C` recovers `sliceRight B c`. -/
theorem sliceRight_curry {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) (c : C _⦋0⦌) :
    curry B ≫ evalAtVertex c D = sliceRight B c := by
  rw [← sliceRight_uncurry (curry B) c, uncurry_curry]

/-- A bifunctor `B : C ⊗ C' ⟶ D` preserves `𝒦`-colimits separately in each variable when every
fixed-variable slice `B(-, c') : C ⟶ D` and `B(c, -) : C' ⟶ D` preserves `𝒦`-colimits. -/
@[expose]
def PreservesColimitsSeparatelyIndexedBy (𝒦 : ObjectProperty SSet.{v}) {C C' D : SSet.{v}}
    (B : C ⊗ C' ⟶ D) : Prop :=
  (∀ c' : C' _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (sliceLeft B c')) ∧
    (∀ c : C _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (sliceRight B c))

/-- A bifunctor `B : C ⊗ C' ⟶ D` preserves `u`-small colimits separately in each variable when
every fixed-variable slice `B(-, c') : C ⟶ D` and `B(c, -) : C' ⟶ D` preserves `u`-small
colimits. -/
@[expose]
def PreservesSmallColimitsSeparately {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) : Prop :=
  (∀ c' : C' _⦋0⦌, PresheafAmbient.PreservesSmallColimits.{u, v} (sliceLeft B c')) ∧
    (∀ c : C _⦋0⦌, PresheafAmbient.PreservesSmallColimits.{u, v} (sliceRight B c))

/-- `PreservesSmallColimits` agrees with `PreservesColimitsIndexedBy smallShapes`. -/
theorem preservesSmallColimits_iff_indexedBy {C D : SSet.{v}} (f : C ⟶ D) :
    PresheafAmbient.PreservesSmallColimits.{u, v} f ↔
      PreservesColimitsIndexedBy smallShapes.{u, v} f :=
  ⟨fun hf _ hK q hq ↦ @hf _ hK q hq, fun hf _ hK q hq ↦ hf hK q hq⟩

/-- `AdmitsSmallColimits` agrees with `AdmitsColimitsIndexedBy smallShapes`. -/
theorem admitsSmallColimits_iff_indexedBy (C : SSet.{v}) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} C ↔
      AdmitsColimitsIndexedBy smallShapes.{u, v} C :=
  ⟨fun hC _ hK d ↦ @hC _ hK d, fun hC _ hK d ↦ hC hK d⟩

/-- `PreservesSmallColimitsSeparately` agrees with
`PreservesColimitsSeparatelyIndexedBy smallShapes`. -/
theorem preservesSmallColimitsSeparately_iff_indexedBy {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) :
    PreservesSmallColimitsSeparately.{u, v} B ↔
      PreservesColimitsSeparatelyIndexedBy smallShapes.{u, v} B :=
  and_congr
    (forall_congr' fun _ ↦ preservesSmallColimits_iff_indexedBy.{u, v} _)
    (forall_congr' fun _ ↦ preservesSmallColimits_iff_indexedBy.{u, v} _)

/-- The full subcategory `Fun^L(C, D) ⊆ Fun(C, D)` spanned by functors preserving `u`-small
colimits. -/
@[expose]
def funL (C D : SSet.{v}) : ((ihom C).obj D).Subcomplex :=
  functorsPreservingColimits smallShapes.{u, v} C D

/-- The full subcategory `Fun^{𝒦, 𝒦}(C × C', D) ⊆ Fun(C × C', D)` spanned by bifunctors preserving
`𝒦`-colimits separately in each variable. -/
@[expose]
def bifunctorsPreservingColimits (𝒦 : ObjectProperty SSet.{v}) (C C' D : SSet.{v}) :
    ((ihom (C ⊗ C')).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦ PreservesColimitsSeparatelyIndexedBy 𝒦
    ((functionSpaceVertexEquiv (C ⊗ C') D).symm (HomotopyCategory.objEquiv x))

/-- The full subcategory `Fun^{L, L}(C × C', D) ⊆ Fun(C × C', D)` spanned by bifunctors preserving
`u`-small colimits separately in each variable. -/
@[expose]
def funLL (C C' D : SSet.{v}) : ((ihom (C ⊗ C')).obj D).Subcomplex :=
  bifunctorsPreservingColimits smallShapes.{u, v} C C' D

@[simp]
theorem functionSpaceVertexEquiv_mem_funL {C D : SSet.{v}} (f : C ⟶ D) :
    functionSpaceVertexEquiv C D f ∈ (funL.{u, v} C D).obj (op ⦋0⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} f := by
  rw [funL, functionSpaceVertexEquiv_mem_functorsPreservingColimits,
    preservesSmallColimits_iff_indexedBy.{u, v}]

@[simp]
theorem functionSpaceVertexEquiv_mem_bifunctorsPreservingColimits
    {𝒦 : ObjectProperty SSet.{v}} {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) :
    functionSpaceVertexEquiv (C ⊗ C') D B ∈
        (bifunctorsPreservingColimits 𝒦 C C' D).obj (op ⦋0⦌) ↔
      PreservesColimitsSeparatelyIndexedBy 𝒦 B := by
  rw [bifunctorsPreservingColimits, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg (PreservesColimitsSeparatelyIndexedBy 𝒦) (Equiv.symm_apply_apply _ B))

@[simp]
theorem functionSpaceVertexEquiv_mem_funLL {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) :
    functionSpaceVertexEquiv (C ⊗ C') D B ∈ (funLL.{u, v} C C' D).obj (op ⦋0⦌) ↔
      PreservesSmallColimitsSeparately.{u, v} B := by
  rw [funLL, functionSpaceVertexEquiv_mem_bifunctorsPreservingColimits,
    preservesSmallColimitsSeparately_iff_indexedBy.{u, v}]

/-- `Fun^L(C, D)` is a quasicategory whenever `D` is a quasicategory. -/
theorem quasicategory_funL (C D : SSet.{v}) [D.Quasicategory] :
    (funL.{u, v} C D : SSet.{v}).Quasicategory := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  unfold funL functorsPreservingColimits
  exact fullSubcategory_quasicategory _

/-- `Fun^{L,L}(C × C', D)` is a quasicategory whenever `D` is a quasicategory. -/
theorem quasicategory_funLL (C C' D : SSet.{v}) [D.Quasicategory] :
    (funLL.{u, v} C C' D : SSet.{v}).Quasicategory := by
  let : ((ihom (C ⊗ C')).obj D).Quasicategory := functorSimplicialSet_quasicategory (C ⊗ C') D
  unfold funLL bifunctorsPreservingColimits
  exact fullSubcategory_quasicategory _

/-! ### Section 2: Colimits in `Fun^𝒦(C, D)` and `Fun^L(C, D)` -/

/-- A full subcategory inclusion reflects colimit diagrams (HTT Remark 1.2.13.7). -/
private theorem isColimitDiagram_of_fullSubcategory {K C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialRightConeDiagram.app K ≫ q
  let c : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d : (simplicialUndercategory (p ≫ i)) _⦋0⦌ :=
    (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
    rfl
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

/-- If `D` admits `𝒦`-colimits, then a `𝒦`-colimit in `Fun(C, D)` of a diagram of
`𝒦`-colimit-preserving functors again preserves `𝒦`-colimits. -/
theorem preservesColimitsIndexedBy_colimitConeApex {𝒦 : ObjectProperty SSet.{v}}
    {K C D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) (hK : 𝒦 K)
    (q : simplicialRightCone K ⟶ (ihom C).obj D)
    (hq : IsColimitDiagram q)
    (hbase : ∀ k : K _⦋0⦌, PreservesColimitsIndexedBy 𝒦
      ((functionSpaceVertexEquiv C D).symm
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv C D).symm (colimitConeApex q)) := by
  have hpoint : ∀ c : C _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex c D) :=
    (isColimitDiagram_functorSimplicialSet_iff q (fun c ↦ hD hK _)).1 hq
  intro L hL r hr
  exact isColimitDiagram_comp_of_pointwise r q (fun x ↦ hpoint (r.app (op ⦋0⦌) x))
    (fun k ↦ hbase k hL r hr)

/-- If `D` admits `𝒦`-colimits, then `Fun^𝒦(C, D)` admits `𝒦`-colimits, computed in `Fun(C, D)`
(and hence pointwise in `D`). -/
theorem admitsColimitsIndexedBy_functorsPreservingColimits {𝒦 : ObjectProperty SSet.{v}}
    {C D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    AdmitsColimitsIndexedBy 𝒦 (functorsPreservingColimits 𝒦 C D : SSet.{v}) := by
  intro K hK p
  let F := functorsPreservingColimits 𝒦 C D
  obtain ⟨r, hrBase, hrCol⟩ :
      ∃ r : simplicialRightCone K ⟶ (ihom C).obj D,
        simplicialRightConeDiagram.app K ≫ r = p ≫ F.ι ∧ IsColimitDiagram r :=
    exists_colimitDiagram_functorSimplicialSet (p ≫ F.ι) (fun c ↦ hD hK _)
  have hbase : ∀ k : K _⦋0⦌, PreservesColimitsIndexedBy 𝒦
      ((functionSpaceVertexEquiv C D).symm
        ((simplicialRightConeDiagram.app K ≫ r).app (op ⦋0⦌) k)) := by
    intro k
    rw [hrBase]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property
  have hApex : PreservesColimitsIndexedBy 𝒦
      ((functionSpaceVertexEquiv C D).symm (colimitConeApex r)) :=
    preservesColimitsIndexedBy_colimitConeApex hD hK r hrCol hbase
  have hRange : Subcomplex.range r ≤ F := by
    refine simplicialJoin_range_le_fullSubcategory _ r ?_ ?_
    · change Subcomplex.range (simplicialRightConeDiagram.app K ≫ r) ≤ F
      rw [hrBase]
      exact (Subfunctor.range_comp_le p F.ι).trans (by rw [Subfunctor.range_ι])
    · refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
      have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst hx
      change PreservesColimitsIndexedBy 𝒦
        ((functionSpaceVertexEquiv C D).symm
          ((simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ r).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)))
      have hEq : (simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ r).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex r :=
        (colimitConeApex_eq_app_coneApex r).symm
      rw [hEq]
      exact hApex
  let r₀ : simplicialRightCone K ⟶ (F : SSet.{v}) := Subcomplex.lift r hRange
  have hr₀_ι : r₀ ≫ F.ι = r := Subcomplex.lift_ι r hRange
  have hr₀_base : simplicialRightConeDiagram.app K ≫ r₀ = p := by
    apply (cancel_mono F.ι).1
    rw [Category.assoc, hr₀_ι, hrBase]
  exact ⟨r₀, hr₀_base, isColimitDiagram_of_fullSubcategory _ r₀ (hr₀_ι.symm ▸ hrCol)⟩

/-- If `D` admits `𝒦`-colimits, then the inclusion `Fun^𝒦(C, D) ↪ Fun(C, D)` both preserves and
reflects `𝒦`-colimit diagrams. -/
theorem isColimitDiagram_functorsPreservingColimits_iff {𝒦 : ObjectProperty SSet.{v}}
    {C D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D)
    {K : SSet.{v}} (hK : 𝒦 K)
    (q : simplicialRightCone K ⟶ (functorsPreservingColimits 𝒦 C D : SSet.{v})) :
    IsColimitDiagram q ↔ IsColimitDiagram (q ≫ (functorsPreservingColimits 𝒦 C D).ι) := by
  let F := functorsPreservingColimits 𝒦 C D
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (F : SSet.{v}).Quasicategory := fullSubcategory_quasicategory (C := (ihom C).obj D) _
  refine ⟨fun hq ↦ ?_, isColimitDiagram_of_fullSubcategory _ q⟩
  let p : K ⟶ (F : SSet.{v}) := simplicialRightConeDiagram.app K ≫ q
  obtain ⟨r, hrBase, hrCol⟩ :
      ∃ r : simplicialRightCone K ⟶ (ihom C).obj D,
        simplicialRightConeDiagram.app K ≫ r = p ≫ F.ι ∧ IsColimitDiagram r :=
    exists_colimitDiagram_functorSimplicialSet (p ≫ F.ι) (fun c ↦ hD hK _)
  have hbase : ∀ k : K _⦋0⦌, PreservesColimitsIndexedBy 𝒦
      ((functionSpaceVertexEquiv C D).symm
        ((simplicialRightConeDiagram.app K ≫ r).app (op ⦋0⦌) k)) := by
    intro k
    rw [hrBase]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) k).property
  have hApex : PreservesColimitsIndexedBy 𝒦
      ((functionSpaceVertexEquiv C D).symm (colimitConeApex r)) :=
    preservesColimitsIndexedBy_colimitConeApex hD hK r hrCol hbase
  have hRange : Subcomplex.range r ≤ F := by
    refine simplicialJoin_range_le_fullSubcategory _ r ?_ ?_
    · change Subcomplex.range (simplicialRightConeDiagram.app K ≫ r) ≤ F
      rw [hrBase]
      exact (Subfunctor.range_comp_le p F.ι).trans (by rw [Subfunctor.range_ι])
    · refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
      have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst hx
      change PreservesColimitsIndexedBy 𝒦
        ((functionSpaceVertexEquiv C D).symm
          ((simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ r).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)))
      have hEq : (simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ r).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex r :=
        (colimitConeApex_eq_app_coneApex r).symm
      rw [hEq]
      exact hApex
  let r₀ : simplicialRightCone K ⟶ (F : SSet.{v}) := Subcomplex.lift r hRange
  have hr₀_ι : r₀ ≫ F.ι = r := Subcomplex.lift_ι r hRange
  have hr₀_base : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r₀ := by
    apply (cancel_mono F.ι).1
    rw [Category.assoc, Category.assoc, hr₀_ι, hrBase]
    rfl
  have hr₀_col : IsColimitDiagram r₀ :=
    isColimitDiagram_of_fullSubcategory _ r₀ (hr₀_ι.symm ▸ hrCol)
  exact isColimitDiagram_comp_of_base_eq F.ι hr₀_base hq hr₀_col (hr₀_ι.symm ▸ hrCol)

/-- If `D` admits `𝒦`-colimits, then a `𝒦`-cone in `Fun^𝒦(C, D)` is a colimit diagram if and
only if its pointwise evaluations in `D` are colimit diagrams. -/
theorem isColimitDiagram_functorsPreservingColimits_iff_pointwise
    {𝒦 : ObjectProperty SSet.{v}} {C D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy 𝒦 D) {K : SSet.{v}} (hK : 𝒦 K)
    (q : simplicialRightCone K ⟶ (functorsPreservingColimits 𝒦 C D : SSet.{v})) :
    IsColimitDiagram q ↔
      ∀ c : C _⦋0⦌,
        IsColimitDiagram (q ≫ (functorsPreservingColimits 𝒦 C D).ι ≫ evalAtVertex c D) := by
  rw [isColimitDiagram_functorsPreservingColimits_iff hD hK q]
  have hPt := isColimitDiagram_functorSimplicialSet_iff
    (c := (q ≫ (functorsPreservingColimits 𝒦 C D).ι :
      simplicialRightCone K ⟶ functorSimplicialSet C D))
    (fun c ↦ hD hK _)
  exact hPt.trans (forall_congr' fun c ↦
    Iff.of_eq (congrArg (fun d : simplicialRightCone K ⟶ D ↦ IsColimitDiagram d)
      (Category.assoc q (functorsPreservingColimits 𝒦 C D).ι (evalAtVertex c D))))

/-- If `D` admits `𝒦`-colimits, then the inclusion `Fun^𝒦(C, D) ↪ Fun(C, D)` preserves
`𝒦`-colimits. -/
theorem preservesColimitsIndexedBy_functorsPreservingColimits_ι
    {𝒦 : ObjectProperty SSet.{v}} {C D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    PreservesColimitsIndexedBy 𝒦 (functorsPreservingColimits 𝒦 C D).ι :=
  fun _ hK q hq ↦ (isColimitDiagram_functorsPreservingColimits_iff hD hK q).1 hq

/-- If `D` admits `u`-small colimits, then `Fun^L(C, D)` admits `u`-small colimits. -/
theorem admitsSmallColimits_funL {C D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (funL.{u, v} C D : SSet.{v}) :=
  (admitsSmallColimits_iff_indexedBy.{u, v} _).2
    (admitsColimitsIndexedBy_functorsPreservingColimits
      ((admitsSmallColimits_iff_indexedBy.{u, v} D).1 hD))

/-- If `D` admits `u`-small colimits, then the inclusion `Fun^L(C, D) ↪ Fun(C, D)` preserves
`u`-small colimits. -/
theorem preservesSmallColimits_funL_ι {C D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (funL.{u, v} C D).ι :=
  (preservesSmallColimits_iff_indexedBy.{u, v} _).2
    (preservesColimitsIndexedBy_functorsPreservingColimits_ι
      ((admitsSmallColimits_iff_indexedBy.{u, v} D).1 hD))

/-- If `D` admits `u`-small colimits, then a `u`-small cone in `Fun^L(C, D)` is a colimit diagram
if and only if its evaluations at all vertices of `C` are colimit diagrams in `D`. -/
theorem isColimitDiagram_funL_iff_pointwise {C D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    {K : SSet.{v}} [hK : FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ (funL.{u, v} C D : SSet.{v})) :
    IsColimitDiagram q ↔
      ∀ c : C _⦋0⦌, IsColimitDiagram (q ≫ (funL.{u, v} C D).ι ≫ evalAtVertex c D) :=
  isColimitDiagram_functorsPreservingColimits_iff_pointwise
    ((admitsSmallColimits_iff_indexedBy.{u, v} D).1 hD) hK q

/-! ### Section 3: Functor-level characterization (HTT Remark 5.5.3.9) -/

/-- A functor `F : C' ⟶ Fun(C, D)` lands in `Fun^𝒦(C, D)` if and only if its uncurried bifunctor
preserves `𝒦`-colimits in the first variable. -/
theorem range_le_functorsPreservingColimits_iff {𝒦 : ObjectProperty SSet.{v}}
    {C C' D : SSet.{v}} (F : C' ⟶ (ihom C).obj D) :
    Subcomplex.range F ≤ functorsPreservingColimits 𝒦 C D ↔
      ∀ c' : C' _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (sliceLeft (uncurry F) c') := by
  constructor
  · intro h c'
    rw [sliceLeft_uncurry]
    exact (mem_fullSubcategory_obj_zero _ _).1 (h (op ⦋0⦌) ⟨c', rfl⟩)
  · intro h
    refine range_le_fullSubcategory_of_vertices _ F fun c' ↦ ?_
    change PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv C D).symm (F.app (op ⦋0⦌) c'))
    rw [← sliceLeft_uncurry F c']
    exact h c'

/-- A functor `F₀ : C' ⟶ Fun^𝒦(C, D)` preserves `𝒦`-colimits if and only if the uncurried
bifunctor `uncurry (F₀ ≫ ι) : C ⊗ C' ⟶ D` preserves `𝒦`-colimits in the second variable. -/
theorem preservesColimitsIndexedBy_toFunctorsPreservingColimits_iff
    {𝒦 : ObjectProperty SSet.{v}} {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy 𝒦 D)
    (F₀ : C' ⟶ (functorsPreservingColimits 𝒦 C D : SSet.{v})) :
    PreservesColimitsIndexedBy 𝒦 F₀ ↔
      ∀ c : C _⦋0⦌, PreservesColimitsIndexedBy 𝒦
        (sliceRight (uncurry (F₀ ≫ (functorsPreservingColimits 𝒦 C D).ι)) c) := by
  constructor
  · intro hF₀ c K hK q hq
    rw [sliceRight_uncurry, Category.assoc]
    exact (isColimitDiagram_functorsPreservingColimits_iff_pointwise hD hK (q ≫ F₀)).1
      (hF₀ hK q hq) c
  · intro h K hK q hq
    refine (isColimitDiagram_functorsPreservingColimits_iff_pointwise hD hK (q ≫ F₀)).2 fun c ↦ ?_
    have hc := h c hK q hq
    rw [sliceRight_uncurry, Category.assoc] at hc
    exact (congrArg (fun d : simplicialRightCone K ⟶ D ↦ IsColimitDiagram d)
      (Category.assoc q F₀ ((functorsPreservingColimits 𝒦 C D).ι ≫ evalAtVertex c D))).mpr hc

/-- **HTT Remark 5.5.3.9 (general shape class `𝒦`, functor level).** A functor
`F : C' ⟶ Fun(C, D)` factors through `Fun^𝒦(C, D)` as a `𝒦`-colimit-preserving functor if and
only if its uncurried bifunctor `uncurry F : C ⊗ C' ⟶ D` preserves `𝒦`-colimits separately in
each variable. -/
theorem factors_and_preservesColimitsIndexedBy_iff {𝒦 : ObjectProperty SSet.{v}}
    {C C' D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D)
    (F : C' ⟶ (ihom C).obj D) :
    (∃ F₀ : C' ⟶ (functorsPreservingColimits 𝒦 C D : SSet.{v}),
        F₀ ≫ (functorsPreservingColimits 𝒦 C D).ι = F ∧ PreservesColimitsIndexedBy 𝒦 F₀) ↔
      PreservesColimitsSeparatelyIndexedBy 𝒦 (uncurry F) := by
  constructor
  · rintro ⟨F₀, hF₀_eq, hF₀_pres⟩
    refine ⟨?_, ?_⟩
    · apply (range_le_functorsPreservingColimits_iff F).1
      rw [← hF₀_eq]
      exact (Subfunctor.range_comp_le F₀ _).trans (by rw [Subfunctor.range_ι])
    · rw [← hF₀_eq]
      exact (preservesColimitsIndexedBy_toFunctorsPreservingColimits_iff hD F₀).1 hF₀_pres
  · rintro ⟨hLeft, hRight⟩
    have hRange : Subcomplex.range F ≤ functorsPreservingColimits 𝒦 C D :=
      (range_le_functorsPreservingColimits_iff F).2 hLeft
    let F₀ : C' ⟶ (functorsPreservingColimits 𝒦 C D : SSet.{v}) := Subcomplex.lift F hRange
    have hF₀_eq : F₀ ≫ (functorsPreservingColimits 𝒦 C D).ι = F := Subcomplex.lift_ι F hRange
    refine ⟨F₀, hF₀_eq, ?_⟩
    apply (preservesColimitsIndexedBy_toFunctorsPreservingColimits_iff hD F₀).2
    rw [hF₀_eq]
    exact hRight

/-- **HTT Remark 5.5.3.9 (`u`-small colimits, functor level).** A functor `F : C' ⟶ Fun(C, D)`
factors through `Fun^L(C, D)` as a small-colimit-preserving functor if and only if its uncurried
bifunctor `uncurry F : C ⊗ C' ⟶ D` preserves `u`-small colimits separately in each variable. -/
theorem factors_and_preservesSmallColimits_iff {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) (F : C' ⟶ (ihom C).obj D) :
    (∃ F₀ : C' ⟶ (funL.{u, v} C D : SSet.{v}),
        F₀ ≫ (funL.{u, v} C D).ι = F ∧ PresheafAmbient.PreservesSmallColimits.{u, v} F₀) ↔
      PreservesSmallColimitsSeparately.{u, v} (uncurry F) := by
  have h := factors_and_preservesColimitsIndexedBy_iff
    ((admitsSmallColimits_iff_indexedBy.{u, v} D).1 hD) F
  rw [preservesSmallColimitsSeparately_iff_indexedBy.{u, v}]
  refine (exists_congr fun F₀ ↦ and_congr_right fun _ ↦
    preservesSmallColimits_iff_indexedBy.{u, v} F₀).trans h

/-- A functor `F₀ : C' ⟶ Fun^L(C, D)` preserves `u`-small colimits if and only if its uncurried
bifunctor `uncurry (F₀ ≫ ι) : C ⊗ C' ⟶ D` preserves `u`-small colimits separately in each
variable. -/
theorem preservesSmallColimits_funL_iff_preservesSmallColimitsSeparately {C C' D : SSet.{v}}
    [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (F₀ : C' ⟶ (funL.{u, v} C D : SSet.{v})) :
    PresheafAmbient.PreservesSmallColimits.{u, v} F₀ ↔
      PreservesSmallColimitsSeparately.{u, v} (uncurry (F₀ ≫ (funL.{u, v} C D).ι)) := by
  rw [← factors_and_preservesSmallColimits_iff.{u, v} hD (F₀ ≫ (funL.{u, v} C D).ι)]
  constructor
  · intro h
    exact ⟨F₀, rfl, h⟩
  · rintro ⟨F₁, hEq, hPres⟩
    have hF : F₁ = F₀ := (cancel_mono (funL.{u, v} C D).ι).1 hEq
    rwa [← hF]

/-- If a bifunctor `B : C ⊗ C' ⟶ D` preserves `u`-small colimits separately in each variable,
then `curry B : C' ⟶ Fun(C, D)` lands in `Fun^L(C, D)`. -/
theorem range_curry_le_funL {C C' D : SSet.{v}} {B : C ⊗ C' ⟶ D}
    (hB : PreservesSmallColimitsSeparately.{u, v} B) :
    Subcomplex.range (curry B) ≤ funL.{u, v} C D :=
  (range_le_functorsPreservingColimits_iff (curry B)).2 fun c' ↦ by
    rw [uncurry_curry]
    exact (preservesSmallColimits_iff_indexedBy.{u, v} _).1 (hB.1 c')

/-- Explicit bijection between `u`-small-colimit-preserving functors `C' ⟶ Fun^L(C, D)` and
bifunctors `C ⊗ C' ⟶ D` preserving `u`-small colimits separately in each variable. -/
@[expose]
def preservesSmallColimitsEquivSeparately {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    { F₀ : C' ⟶ (funL.{u, v} C D : SSet.{v}) //
        PresheafAmbient.PreservesSmallColimits.{u, v} F₀ } ≃
      { B : C ⊗ C' ⟶ D // PreservesSmallColimitsSeparately.{u, v} B } where
  toFun F₀ := ⟨uncurry (F₀.val ≫ (funL.{u, v} C D).ι),
    (preservesSmallColimits_funL_iff_preservesSmallColimitsSeparately.{u, v} hD F₀.val).1
      F₀.property⟩
  invFun B :=
    let F₀ : C' ⟶ (funL.{u, v} C D : SSet.{v}) :=
      Subcomplex.lift (curry B.val) (range_curry_le_funL B.property)
    ⟨F₀, (preservesSmallColimits_funL_iff_preservesSmallColimitsSeparately.{u, v} hD F₀).2 (by
      change PreservesSmallColimitsSeparately.{u, v}
        (uncurry (Subcomplex.lift (curry B.val) (range_curry_le_funL B.property) ≫
          (funL.{u, v} C D).ι))
      rw [Subcomplex.lift_ι, uncurry_curry]
      exact B.property)⟩
  left_inv F₀ := by
    apply Subtype.ext
    apply (cancel_mono (funL.{u, v} C D).ι).1
    dsimp only
    rw [Subcomplex.lift_ι, curry_uncurry]
  right_inv B := by
    apply Subtype.ext
    dsimp only
    rw [Subcomplex.lift_ι, uncurry_curry]

/-! ### Section 4: Simplicial isomorphism `Fun^L(C', Fun^L(C, D)) ≅ Fun^{L,L}(C × C', D)` -/

/-- On vertices, `selfEnrichmentTensorIso C C'` sends a bifunctor `B : C ⊗ C' ⟶ D` to its
curried functor `curry B : C' ⟶ Fun(C, D)`. -/
private theorem selfEnrichmentTensorIso_hom_vertex {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) :
    ((selfEnrichmentTensorIso C C').hom.app D).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (C ⊗ C') D B) =
      functionSpaceVertexEquiv C' ((ihom C).obj D) (curry B) := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective (A := C')
  apply uncurry_injective (A := C)
  have hcomp : SSet.yonedaEquiv.symm (((selfEnrichmentTensorIso C C').hom.app D).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (C ⊗ C') D B)) =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (C ⊗ C') D B) ≫
        (selfEnrichmentTensorIso C C').hom.app D := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hcomp, selfEnrichmentTensorIso_uncurry,
    uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv,
    uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv,
    uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- On vertices, `(selfEnrichmentTensorIso C C').inv` sends a functor `F : C' ⟶ Fun(C, D)` to
its uncurried bifunctor `uncurry F : C ⊗ C' ⟶ D`. -/
private theorem selfEnrichmentTensorIso_inv_vertex {C C' D : SSet.{v}}
    (F : C' ⟶ (ihom C).obj D) :
    ((selfEnrichmentTensorIso C C').inv.app D).app (op ⦋0⦌)
        (functionSpaceVertexEquiv C' ((ihom C).obj D) F) =
      functionSpaceVertexEquiv (C ⊗ C') D (uncurry F) := by
  have h := selfEnrichmentTensorIso_hom_vertex (uncurry F)
  rw [curry_uncurry] at h
  rw [← h]
  change (((selfEnrichmentTensorIso C C').hom.app D ≫
    (selfEnrichmentTensorIso C C').inv.app D).app (op ⦋0⦌)) _ = _
  have hIso : (selfEnrichmentTensorIso C C').hom.app D ≫
      (selfEnrichmentTensorIso C C').inv.app D = 𝟙 _ :=
    Iso.hom_inv_id ((selfEnrichmentTensorIso C C').app D)
  rw [hIso]
  rfl

/-- Evaluating `uncurry g` at a vertex `(c', t)` of `C' ⊗ T` applies `evalAtVertex c'` to `g(t)`. -/
private theorem uncurry_app_zero {C' T X : SSet.{v}} (g : T ⟶ (ihom C').obj X)
    (c' : C' _⦋0⦌) (t : T _⦋0⦌) :
    (uncurry g).app (op ⦋0⦌) (c', t) = (evalAtVertex c' X).app (op ⦋0⦌) (g.app (op ⦋0⦌) t) := by
  let pt : (C' ⊗ T) _⦋0⦌ := (c', t)
  have hPair : SSet.yonedaEquiv.symm pt =
      lift (SSet.const c') (𝟙 (Δ[0] : SSet.{v})) ≫ (C' ◁ SSet.yonedaEquiv.symm t) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc, whiskerLeft_fst,
        lift_fst, SSet.yonedaEquiv_const]
      rfl
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      rfl
  apply SSet.yonedaEquiv.symm.injective
  have hL : SSet.yonedaEquiv.symm ((uncurry g).app (op ⦋0⦌) pt) =
      SSet.yonedaEquiv.symm pt ≫ uncurry g := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hR : SSet.yonedaEquiv.symm ((evalAtVertex c' X).app (op ⦋0⦌) (g.app (op ⦋0⦌) t)) =
      (SSet.yonedaEquiv.symm t ≫ g) ≫ evalAtVertex c' X := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  change SSet.yonedaEquiv.symm ((uncurry g).app (op ⦋0⦌) pt) = _
  rw [hL, hR, hPair, Category.assoc, ← uncurry_natural_left, comp_evalAtVertex]

/-- Evaluating a function-space vertex `functionSpaceVertexEquiv A B f` at `a` returns `f(a)`. -/
private theorem evalAtVertex_functionSpaceVertexEquiv_local {A B : SSet.{v}}
    (f : A ⟶ B) (a : A _⦋0⦌) :
    (evalAtVertex a B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) = f.app (op ⦋0⦌) a := by
  apply SSet.yonedaEquiv.symm.injective
  have hL : SSet.yonedaEquiv.symm
      ((evalAtVertex a B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f)) =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f) ≫ evalAtVertex a B := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hR : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) a) = SSet.const a ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [hL, hR, comp_evalAtVertex, uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv,
    lift_fst_assoc]

/-- **HTT Remark 5.5.3.9 (general shape class `𝒦`, simplicial isomorphism).**
For any quasicategory `D` admitting `𝒦`-colimits and arbitrary simplicial sets `C, C'`,
currying restricts to an isomorphism of simplicial sets
`Fun^𝒦(C', Fun^𝒦(C, D)) ≅ Fun^{𝒦, 𝒦}(C × C', D)`. -/
def functorsPreservingColimitsCurryingIso {𝒦 : ObjectProperty SSet.{v}}
    {C C' D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsPreservingColimits 𝒦 C' (functorsPreservingColimits 𝒦 C D : SSet.{v}) : SSet.{v}) ≅
      (bifunctorsPreservingColimits 𝒦 C C' D : SSet.{v}) := by
  let F := functorsPreservingColimits 𝒦 C D
  let L := functorsPreservingColimits 𝒦 C' (F : SSet.{v})
  let B := bifunctorsPreservingColimits 𝒦 C C' D
  let e := (selfEnrichmentTensorIso C C').app D
  let : PreservesLimits (ihom C') := (ihom.adjunction C').rightAdjoint_preservesLimits
  have hMonoPost : Mono ((ihom C').map F.ι) := inferInstance
  -- Forward map `L ⟶ B` induced by `L.ι ≫ (ihom C').map F.ι ≫ e.inv`.
  have hRangeHom : Subcomplex.range (L.ι ≫ (ihom C').map F.ι ≫ e.inv) ≤ B := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    obtain ⟨F₀, hF₀⟩ := (functionSpaceVertexEquiv C' (F : SSet.{v})).surjective x.val
    have hxPres : PreservesColimitsIndexedBy 𝒦 F₀ := by
      have hx := x.property
      rw [← hF₀, functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx
      exact hx
    have hVal : (L.ι ≫ (ihom C').map F.ι ≫ e.inv).app (op ⦋0⦌) x =
        functionSpaceVertexEquiv (C ⊗ C') D (uncurry (F₀ ≫ F.ι)) := by
      change (e.inv.app (op ⦋0⦌)) (((ihom C').map F.ι).app (op ⦋0⦌) x.val) = _
      rw [← hF₀, functionSpaceVertexEquiv_post]
      exact selfEnrichmentTensorIso_inv_vertex (F₀ ≫ F.ι)
    change PreservesColimitsSeparatelyIndexedBy 𝒦
      ((functionSpaceVertexEquiv (C ⊗ C') D).symm
        ((L.ι ≫ (ihom C').map F.ι ≫ e.inv).app (op ⦋0⦌) x))
    rw [hVal, Equiv.symm_apply_apply]
    exact (factors_and_preservesColimitsIndexedBy_iff hD (F₀ ≫ F.ι)).1 ⟨F₀, rfl, hxPres⟩
  let homMap : (L : SSet.{v}) ⟶ (B : SSet.{v}) := Subcomplex.lift _ hRangeHom
  -- Backward map `B ⟶ L`: first lift `uncurry (B.ι ≫ e.hom) : C' ⊗ B ⟶ Fun(C, D)` into `F`.
  have hRangeMid : Subcomplex.range (uncurry (B.ι ≫ e.hom)) ≤ F := by
    refine range_le_fullSubcategory_of_vertices _ _ fun p ↦ ?_
    rcases p with ⟨c', b⟩
    obtain ⟨β, hβ⟩ := (functionSpaceVertexEquiv (C ⊗ C') D).surjective b.val
    have hbSep : PreservesColimitsSeparatelyIndexedBy 𝒦 β := by
      have hb := b.property
      rw [← hβ, functionSpaceVertexEquiv_mem_bifunctorsPreservingColimits] at hb
      exact hb
    have hEval : (uncurry (B.ι ≫ e.hom)).app (op ⦋0⦌) (c', b) =
        (curry β).app (op ⦋0⦌) c' := by
      rw [uncurry_app_zero]
      have hge : (B.ι ≫ e.hom).app (op ⦋0⦌) b =
          functionSpaceVertexEquiv C' ((ihom C).obj D) (curry β) := by
        change (e.hom.app (op ⦋0⦌)) b.val = _
        rw [← hβ]
        exact selfEnrichmentTensorIso_hom_vertex β
      rw [hge, evalAtVertex_functionSpaceVertexEquiv_local]
    change PreservesColimitsIndexedBy 𝒦
      ((functionSpaceVertexEquiv C D).symm ((uncurry (B.ι ≫ e.hom)).app (op ⦋0⦌) (c', b)))
    rw [hEval, sliceLeft_curry]
    exact hbSep.1 c'
  let mid : (B : SSet.{v}) ⟶ (ihom C').obj (F : SSet.{v}) :=
    curry (Subcomplex.lift (uncurry (B.ι ≫ e.hom)) hRangeMid)
  have hMid : mid ≫ (ihom C').map F.ι = B.ι ≫ e.hom := by
    apply uncurry_injective
    rw [uncurry_natural_right]
    dsimp only [mid]
    rw [uncurry_curry, Subcomplex.lift_ι]
  -- Next lift `mid : B ⟶ Fun(C', F)` into `L = Fun^𝒦(C', F)`.
  have hRangeInv : Subcomplex.range mid ≤ L := by
    refine range_le_fullSubcategory_of_vertices _ mid fun b ↦ ?_
    obtain ⟨β, hβ⟩ := (functionSpaceVertexEquiv (C ⊗ C') D).surjective b.val
    have hbSep : PreservesColimitsSeparatelyIndexedBy 𝒦 β := by
      have hb := b.property
      rw [← hβ, functionSpaceVertexEquiv_mem_bifunctorsPreservingColimits] at hb
      exact hb
    let F₀ : C' ⟶ (F : SSet.{v}) :=
      (functionSpaceVertexEquiv C' (F : SSet.{v})).symm (mid.app (op ⦋0⦌) b)
    have hF₀_eq : F₀ ≫ F.ι = curry β := by
      apply (functionSpaceVertexEquiv C' ((ihom C).obj D)).injective
      rw [← functionSpaceVertexEquiv_post]
      change (((ihom C').map F.ι).app (op ⦋0⦌)) (functionSpaceVertexEquiv C' (F : SSet.{v}) F₀) = _
      dsimp only [F₀]
      rw [Equiv.apply_symm_apply]
      change (mid ≫ (ihom C').map F.ι).app (op ⦋0⦌) b = _
      rw [hMid]
      change (e.hom.app (op ⦋0⦌)) b.val = _
      rw [← hβ]
      exact selfEnrichmentTensorIso_hom_vertex β
    change PreservesColimitsIndexedBy 𝒦 F₀
    apply (preservesColimitsIndexedBy_toFunctorsPreservingColimits_iff hD F₀).2
    rw [hF₀_eq, uncurry_curry]
    exact hbSep.2
  let invMap : (B : SSet.{v}) ⟶ (L : SSet.{v}) := Subcomplex.lift mid hRangeInv
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono L.ι).1
    apply (cancel_mono ((ihom C').map F.ι)).1
    simp only [Category.assoc, Category.id_comp, invMap, homMap]
    rw [Subcomplex.lift_ι_assoc, hMid, Subcomplex.lift_ι_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply (cancel_mono B.ι).1
    simp only [Category.assoc, Category.id_comp, invMap, homMap]
    rw [Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, ← Category.assoc mid, hMid, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- The forward map of `functorsPreservingColimitsCurryingIso` commutes with the ambient currying
isomorphism `(selfEnrichmentTensorIso C C').inv.app D`. -/
@[reassoc (attr := simp)]
theorem functorsPreservingColimitsCurryingIso_hom_ι {𝒦 : ObjectProperty SSet.{v}}
    {C C' D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsPreservingColimitsCurryingIso hD).hom ≫
        (bifunctorsPreservingColimits 𝒦 C C' D).ι =
      (functorsPreservingColimits 𝒦 C' (functorsPreservingColimits 𝒦 C D : SSet.{v})).ι ≫
        (ihom C').map (functorsPreservingColimits 𝒦 C D).ι ≫
          (selfEnrichmentTensorIso C C').inv.app D := by
  dsimp only [functorsPreservingColimitsCurryingIso]
  exact Subcomplex.lift_ι _ _

/-- The inverse map of `functorsPreservingColimitsCurryingIso` commutes with the ambient currying
isomorphism `(selfEnrichmentTensorIso C C').hom.app D`. -/
@[reassoc (attr := simp)]
theorem functorsPreservingColimitsCurryingIso_inv_ι {𝒦 : ObjectProperty SSet.{v}}
    {C C' D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsPreservingColimitsCurryingIso hD).inv ≫
        (functorsPreservingColimits 𝒦 C' (functorsPreservingColimits 𝒦 C D : SSet.{v})).ι ≫
          (ihom C').map (functorsPreservingColimits 𝒦 C D).ι =
      (bifunctorsPreservingColimits 𝒦 C C' D).ι ≫
        (selfEnrichmentTensorIso C C').hom.app D := by
  have h := congrArg (fun f ↦ (functorsPreservingColimitsCurryingIso hD).inv ≫ f ≫
      (selfEnrichmentTensorIso C C').hom.app D)
    (functorsPreservingColimitsCurryingIso_hom_ι (C := C) (C' := C') hD)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  have hIso : (selfEnrichmentTensorIso C C').inv.app D ≫
      (selfEnrichmentTensorIso C C').hom.app D = 𝟙 _ :=
    Iso.inv_hom_id ((selfEnrichmentTensorIso C C').app D)
  rw [hIso] at h
  change _ = _ ≫ _ ≫ _ ≫ 𝟙 ((ihom C').obj ((ihom C).obj D)) at h
  rw [Category.comp_id] at h
  exact h.symm

/-- On vertices, `(functorsPreservingColimitsCurryingIso hD).hom` sends a `𝒦`-colimit-preserving
functor `F₀ : C' ⟶ Fun^𝒦(C, D)` to its uncurried bifunctor `uncurry (F₀ ≫ ι) : C ⊗ C' ⟶ D`. -/
theorem functorsPreservingColimitsCurryingIso_hom_vertex {𝒦 : ObjectProperty SSet.{v}}
    {C C' D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦 D)
    (F₀ : C' ⟶ (functorsPreservingColimits 𝒦 C D : SSet.{v}))
    (hF₀ : PreservesColimitsIndexedBy 𝒦 F₀) :
    ((functorsPreservingColimitsCurryingIso hD).hom.app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv C' _ F₀,
          (functionSpaceVertexEquiv_mem_functorsPreservingColimits F₀).2 hF₀⟩).val =
      functionSpaceVertexEquiv (C ⊗ C') D
        (uncurry (F₀ ≫ (functorsPreservingColimits 𝒦 C D).ι)) := by
  have h := congrArg
    (fun m : (functorsPreservingColimits 𝒦 C' _ : SSet.{v}) ⟶ (ihom (C ⊗ C')).obj D ↦
      m.app (op ⦋0⦌) ⟨functionSpaceVertexEquiv C' _ F₀,
        (functionSpaceVertexEquiv_mem_functorsPreservingColimits F₀).2 hF₀⟩)
    (functorsPreservingColimitsCurryingIso_hom_ι (C := C) (C' := C') hD)
  change _ = ((selfEnrichmentTensorIso C C').inv.app D).app (op ⦋0⦌)
    (((ihom C').map (functorsPreservingColimits 𝒦 C D).ι).app (op ⦋0⦌)
      (functionSpaceVertexEquiv C' _ F₀)) at h
  rw [functionSpaceVertexEquiv_post, selfEnrichmentTensorIso_inv_vertex] at h
  exact h

/-- **HTT Remark 5.5.3.9 (`u`-small colimits, simplicial isomorphism).**
For any quasicategory `D` admitting `u`-small colimits and arbitrary simplicial sets `C, C'`,
currying yields a canonical isomorphism of simplicial sets
`Fun^L(C', Fun^L(C, D)) ≅ Fun^{L, L}(C × C', D)`. -/
@[expose]
def funLCurryingIso {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    (funL.{u, v} C' (funL.{u, v} C D : SSet.{v}) : SSet.{v}) ≅
      (funLL.{u, v} C C' D : SSet.{v}) :=
  functorsPreservingColimitsCurryingIso ((admitsSmallColimits_iff_indexedBy.{u, v} D).1 hD)

/-- Compatibility of `funLCurryingIso.hom` with the ambient currying isomorphism. -/
@[reassoc (attr := simp)]
theorem funLCurryingIso_hom_ι {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    (funLCurryingIso.{u, v} (C := C) (C' := C') hD).hom ≫ (funLL.{u, v} C C' D).ι =
      (funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫
        (ihom C').map (funL.{u, v} C D).ι ≫
          (selfEnrichmentTensorIso C C').inv.app D :=
  functorsPreservingColimitsCurryingIso_hom_ι _

/-- Compatibility of `funLCurryingIso.inv` with the ambient currying isomorphism. -/
@[reassoc (attr := simp)]
theorem funLCurryingIso_inv_ι {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    (funLCurryingIso.{u, v} (C := C) (C' := C') hD).inv ≫
        (funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫
          (ihom C').map (funL.{u, v} C D).ι =
      (funLL.{u, v} C C' D).ι ≫ (selfEnrichmentTensorIso C C').hom.app D :=
  functorsPreservingColimitsCurryingIso_inv_ι _

/-- On vertices, `(funLCurryingIso hD).hom` sends a small-colimit-preserving functor
`F₀ : C' ⟶ Fun^L(C, D)` to `uncurry (F₀ ≫ ι) : C ⊗ C' ⟶ D`. -/
theorem funLCurryingIso_hom_vertex {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (F₀ : C' ⟶ (funL.{u, v} C D : SSet.{v}))
    (hF₀ : PresheafAmbient.PreservesSmallColimits.{u, v} F₀) :
    ((funLCurryingIso.{u, v} (C := C) (C' := C') hD).hom.app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv C' _ F₀, (functionSpaceVertexEquiv_mem_funL F₀).2 hF₀⟩).val =
      functionSpaceVertexEquiv (C ⊗ C') D (uncurry (F₀ ≫ (funL.{u, v} C D).ι)) :=
  functorsPreservingColimitsCurryingIso_hom_vertex _ F₀
    ((preservesSmallColimits_iff_indexedBy.{u, v} F₀).1 hF₀)

/-- On vertices, `(funLCurryingIso hD).inv` sends a separately small-colimit-preserving bifunctor
`B : C ⊗ C' ⟶ D` to a vertex of `Fun^L(C', Fun^L(C, D))` whose image in `Fun(C', Fun(C, D))` is
`curry B`. -/
theorem funLCurryingIso_inv_vertex {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (B : C ⊗ C' ⟶ D) (hB : PreservesSmallColimitsSeparately.{u, v} B) :
    (((ihom C').map (funL.{u, v} C D).ι).app (op ⦋0⦌))
        (((funLCurryingIso.{u, v} (C := C) (C' := C') hD).inv.app (op ⦋0⦌)
          ⟨functionSpaceVertexEquiv (C ⊗ C') D B,
            (functionSpaceVertexEquiv_mem_funLL B).2 hB⟩).val) =
      functionSpaceVertexEquiv C' ((ihom C).obj D) (curry B) := by
  have h := congrArg
    (fun m : (funLL.{u, v} C C' D : SSet.{v}) ⟶ (ihom C').obj ((ihom C).obj D) ↦
      m.app (op ⦋0⦌) ⟨functionSpaceVertexEquiv (C ⊗ C') D B,
        (functionSpaceVertexEquiv_mem_funLL B).2 hB⟩)
    (funLCurryingIso_inv_ι.{u, v} (C := C) (C' := C') hD)
  change _ = ((selfEnrichmentTensorIso C C').hom.app D).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (C ⊗ C') D B) at h
  exact h.trans (selfEnrichmentTensorIso_hom_vertex B)

/-- `funLCurryingIso.hom` is a categorical equivalence in `SSet.categoricalEquivalences`. -/
theorem categoricalEquivalences_funLCurryingIso_hom {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    SSet.categoricalEquivalences (funLCurryingIso.{u, v} (C := C) (C' := C') hD).hom :=
  SSet.categoricalEquivalences.of_isIso _

/-- `funLCurryingIso.hom` is a categorical equivalence in the Book's sense. -/
theorem isCategoricalEquivalence_funLCurryingIso_hom {C C' D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    SimplicialMap.IsCategoricalEquivalence (funLCurryingIso.{u, v} (C := C) (C' := C') hD).hom :=
  SimplicialMap.IsCategoricalEquivalence.of_isIso _

/-! ### Section 5: Specialization to presentable ∞-categories (HTT Remark 5.5.3.9) -/

/-- **HTT Remark 5.5.3.9 (presentable specialization, functor level).**
For presentable ∞-categories `C`, `C'`, `D`, a functor `F : C' ⟶ Fun(C, D)` factors through
`Fun^L(C, D)` as a small-colimit-preserving functor if and only if its uncurried bifunctor
`uncurry F : C ⊗ C' ⟶ D` preserves `u`-small colimits separately in each variable. -/
theorem factors_and_preservesSmallColimits_iff_of_presentable {C C' D : SSet.{v}}
    [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (_hC : IsPresentableQuasicategory.{u, v} C)
    (_hC' : IsPresentableQuasicategory.{u, v} C')
    (hD : IsPresentableQuasicategory.{u, v} D)
    (F : C' ⟶ (ihom C).obj D) :
    (∃ F₀ : C' ⟶ (funL.{u, v} C D : SSet.{v}),
        F₀ ≫ (funL.{u, v} C D).ι = F ∧ PresheafAmbient.PreservesSmallColimits.{u, v} F₀) ↔
      PreservesSmallColimitsSeparately.{u, v} (uncurry F) :=
  factors_and_preservesSmallColimits_iff.{u, v} hD.2 F

/-- **HTT Remark 5.5.3.9 (presentable specialization, simplicial isomorphism).**
For presentable ∞-categories `C`, `C'`, `D`, currying induces a canonical simplicial isomorphism
`Fun^L(C', Fun^L(C, D)) ≅ Fun^{L, L}(C × C', D)`. -/
@[expose]
def funLCurryingIso_of_presentable {C C' D : SSet.{v}}
    [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (_hC : IsPresentableQuasicategory.{u, v} C)
    (_hC' : IsPresentableQuasicategory.{u, v} C')
    (hD : IsPresentableQuasicategory.{u, v} D) :
    (funL.{u, v} C' (funL.{u, v} C D : SSet.{v}) : SSet.{v}) ≅
      (funLL.{u, v} C C' D : SSet.{v}) :=
  funLCurryingIso.{u, v} hD.2

/-- **HTT Remark 5.5.3.9 (presentable specialization, categorical equivalence).**
For presentable ∞-categories `C`, `C'`, `D`, the currying comparison
`Fun^L(C', Fun^L(C, D)) ⟶ Fun^{L, L}(C × C', D)` is a categorical equivalence. -/
theorem categoricalEquivalences_funLCurryingIso_of_presentable {C C' D : SSet.{v}}
    [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, v} C)
    (hC' : IsPresentableQuasicategory.{u, v} C')
    (hD : IsPresentableQuasicategory.{u, v} D) :
    SSet.categoricalEquivalences (funLCurryingIso_of_presentable.{u, v} hC hC' hD).hom :=
  categoricalEquivalences_funLCurryingIso_hom.{u, v} hD.2

end

end HigherToposTheory.ColimitPreservingBifunctors

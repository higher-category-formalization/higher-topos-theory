module

import HigherToposTheory.Chapter7.KSpaceRelativeRealization
import Mathlib.Topology.UnitInterval

/-!
# Moving examples for k-space relative realization base change (HTT Remark 7.1.5.4)

1. **Tensor–product homeomorphism**: for `X = I` (the unit interval) and `K = Δ[1]`,
   `kTensorProdHomeo` gives a homeomorphism `I ⊗ Δ[1] ≃ₜ I ×ₖ |Δ[1]|`, sending distinct
   nonconstant simplex points `(0, v₀)` and `(1, v₁)` to distinct points of `I ×ₖ |Δ[1]|`.
2. **Nonconstant base-change isomorphism**: let `f : I ⟶ I` be the nonconstant reflection
   `t ↦ 1 - t` on the weakly Hausdorff k-space `I`, and let `F` be the nonconstant simplicial
   presheaf on `paracompactOpens I` sending `U` to `Δ[0]` if `U ⊆ [0, 1)` and `∅` otherwise
   (i.e. the representable presheaf of the proper open `U₀ = [0, 1)`).
   - `F` is nonconstant (`F(U₀)` is nonempty while `F(⊤)` is empty).
   - `kBaseChangeRealizationIso` yields a literal homeomorphism over `I` between `|q^* F|_I` and
     `f^*(|F|_I)`, and `BaseChangeRealization.baseChangeComparison f F` is a simplicial
     isomorphism on `relativeSingularSet _ U` for every open `U ⊆ I` and a weak equivalence in
     `spacesOverBaseModelCategory`.
   - Under `f(t) = 1 - t`, the pullback presheaf moves the open support from `[0, 1)` to `(0, 1]`,
     so the base-changed realization has fiber nonempty over `1` and empty over `0`.
3. **Scope limitation witness**: `ArensFort` is paracompact Hausdorff but not compactly generated,
   confirming that the k-space approach covers strictly fewer spaces than all paracompact Hausdorff
   spaces.
-/

open CategoryTheory Convexity Opposite SSet TopologicalSpace unitInterval
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.KSpaceDependentProduct
open HigherToposTheory.KSpaceRelativeRealization
open scoped Simplicial Classical

namespace HigherToposTheory.Examples.KSpaceRelativeRealization

noncomputable section

/-- The unit interval `I = [0, 1]` as a weakly Hausdorff k-space. -/
abbrev KI : CompactlyGenerated.{0, 0} := CompactlyGenerated.of unitInterval

theorem hI : IsWeakHausdorff KI := isWeakHausdorff_of_t2 unitInterval

/-- The nonconstant reflection `t ↦ 1 - t` on the unit interval. -/
def reflectI : KI ⟶ KI :=
  kHom ⟨fun t : unitInterval ↦ unitInterval.symm t, continuous_symm⟩

theorem reflectI_nonconstant : kMap reflectI 0 ≠ kMap reflectI 1 := by
  intro h
  have hval := congrArg Subtype.val h
  simp [reflectI, kMap, kHom] at hval

/-- The proper open `F_σ` subset `[0, 1) ⊆ I`. -/
def halfOpen : Opens KI.toTop :=
  ⟨Set.ofPred fun t : unitInterval ↦ t ≠ 1, (isClosed_singleton (x := (1 : unitInterval))).isOpen_compl⟩

theorem halfOpen_mem_paracompactOpens : halfOpen ∈ paracompactOpens KI.toTop := by
  refine ⟨halfOpen.isOpen, fun n : ℕ ↦ Set.ofPred fun t : unitInterval ↦ (t : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2),
    ?_, ?_⟩
  · intro n
    exact isClosed_le continuous_subtype_val continuous_const
  · ext t
    simp only [halfOpen, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro ht
      have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht (Subtype.ext h))
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (t : ℝ)))
      refine ⟨n, ?_⟩
      have hpos : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 1 / ((n : ℝ) + 2) < 1 - (t : ℝ) := by
        rw [div_lt_iff₀ hpos2]
        have h2 : 1 < (n : ℝ) * (1 - (t : ℝ)) := (div_lt_iff₀ hpos).mp hn
        nlinarith
      linarith
    · rintro ⟨n, hn⟩ heq
      have h1 : (t : ℝ) = 1 := congrArg Subtype.val heq
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith

/-- Nonconstant simplicial presheaf on `paracompactOpens I`: `Δ[0]` on opens contained in `[0, 1)`
and `⊥` on opens containing `1`. -/
def halfOpenPresheaf : (paracompactOpens KI.toTop)ᵒᵖ ⥤ SSet.{0} where
  obj U := if U.unop.1 ≤ halfOpen then (Δ[0] : SSet.{0}) else (⊥_ SSet.{0})
  map {U V} g :=
    if hU : U.unop.1 ≤ halfOpen then
      have hV : V.unop.1 ≤ halfOpen := (show V.unop.1 ≤ U.unop.1 from leOfHom g.unop).trans hU
      eqToHom (by simp only [hU, ↓reduceIte]) ≫
        𝟙 (Δ[0] : SSet.{0}) ≫
        eqToHom (by simp only [hV, ↓reduceIte])
    else
      eqToHom (by simp only [hU, ↓reduceIte]) ≫ Limits.initial.to _
  map_id U := by
    by_cases hU : U.unop.1 ≤ halfOpen
    · simp only [hU, ↓reduceDIte, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · simp only [hU, ↓reduceDIte]
      have h0 : (if U.unop.1 ≤ halfOpen then (Δ[0] : SSet.{0}) else (⊥_ SSet.{0})) = (⊥_ SSet.{0}) := by
        simp only [hU, ↓reduceIte]
      have he : Limits.initial.to (if U.unop.1 ≤ halfOpen then (Δ[0] : SSet.{0}) else (⊥_ SSet.{0})) =
          eqToHom h0.symm := Limits.initial.hom_ext _ _
      rw [he, eqToHom_trans, eqToHom_refl]
  map_comp {U V W} f g := by
    by_cases hU : U.unop.1 ≤ halfOpen
    · have hV : V.unop.1 ≤ halfOpen := (show V.unop.1 ≤ U.unop.1 from leOfHom f.unop).trans hU
      simp only [hU, hV, ↓reduceDIte, Category.id_comp, eqToHom_trans]
    · simp only [hU, ↓reduceDIte]
      rw [Category.assoc]
      congr 1
      apply Limits.initial.hom_ext

theorem halfOpenPresheaf_nonempty_on_halfOpen :
    Nonempty ((halfOpenPresheaf.obj (op ⟨halfOpen, halfOpen_mem_paracompactOpens⟩)) _⦋0⦌) := by
  have h : halfOpenPresheaf.obj (op ⟨halfOpen, halfOpen_mem_paracompactOpens⟩) = (Δ[0] : SSet.{0}) := by
    simp only [halfOpenPresheaf, le_rfl, ↓reduceIte]
  rw [h]
  exact ⟨stdSimplex.obj₀Equiv.symm 0⟩

theorem halfOpenPresheaf_isEmpty_on_top :
    IsEmpty ((halfOpenPresheaf.obj (op ⟨⊤, univ_mem_paracompactOpenBasis⟩)) _⦋0⦌) := by
  have hne : ¬ ((⊤ : Opens KI.toTop) ≤ halfOpen) := fun h ↦
    (h (Set.mem_univ (1 : unitInterval)) : (1 : unitInterval) ≠ 1) rfl
  have h : halfOpenPresheaf.obj (op ⟨⊤, univ_mem_paracompactOpenBasis⟩) = (⊥_ SSet.{0}) := by
    simp only [halfOpenPresheaf, hne, ↓reduceIte]
  rw [h]
  let emptySSet : SSet.{0} := (Functor.const _).obj PEmpty.{1}
  exact ⟨fun x ↦ PEmpty.elim ((Limits.initial.to emptySSet).app (op ⦋0⦌) x)⟩

/-- Strict base-change homeomorphism over `I` for `reflectI` and the nonconstant presheaf
`halfOpenPresheaf`. -/
def reflectI_baseChangeIso :
    (kRelativeRealization KI (paracompactOpens KI.toTop)).obj
        ((pullbackPresheaf (TopCat.ofHom (kMap reflectI))).obj halfOpenPresheaf) ≅
      (closedBaseChange hI reflectI).obj
        ((kRelativeRealization KI (paracompactOpens KI.toTop)).obj halfOpenPresheaf) :=
  (kBaseChangeRealizationIso hI reflectI (openFσPreimageOp (TopCat.ofHom (kMap reflectI)))
    (openFσPreimageOp_eq reflectI)).app halfOpenPresheaf

/-- The topological base-change comparison morphism for `reflectI` and `halfOpenPresheaf` is a
weak equivalence in `spacesOverBaseModelCategory` (via the k-space isomorphism). -/
theorem reflectI_baseChangeComparison_weakEquivalence :
    letI := spacesOverBaseModelCategory KI.toTop (paracompactOpens KI.toTop)
    HomotopicalAlgebra.WeakEquivalence
      (baseChangeComparison (TopCat.ofHom (kMap reflectI)) halfOpenPresheaf) :=
  isWeakEquivalence_baseChangeComparison_of_compactlyGenerated hI reflectI halfOpenPresheaf

/-- The base-changed realization along `reflectI` has a point over `1 ∈ I` (since `reflectI 1 = 0 ∈ [0, 1)`). -/
theorem reflectI_baseChange_fiber_at_one_nonempty :
    ∃ z : ((closedBaseChange hI reflectI).obj
      ((kRelativeRealization KI (paracompactOpens KI.toTop)).obj halfOpenPresheaf)).left,
      kMap ((closedBaseChange hI reflectI).obj
        ((kRelativeRealization KI (paracompactOpens KI.toTop)).obj halfOpenPresheaf)).hom z =
        (1 : unitInterval) := by
  let U₀ : paracompactOpens KI.toTop := ⟨halfOpen, halfOpen_mem_paracompactOpens⟩
  have h0 : (0 : unitInterval) ∈ halfOpen := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num at hval
  let a : (halfOpenPresheaf.obj (op U₀)).obj (op ⦋0⦌) :=
    (halfOpenPresheaf_nonempty_on_halfOpen).some
  let y : RelativeRealization.Space halfOpenPresheaf :=
    RelativeRealization.ι halfOpenPresheaf U₀ ⦋0⦌ a (⟨(0 : unitInterval), h0⟩, StdSimplex.single 0)
  have hcond : kMap reflectI (1 : unitInterval) =
      kMap ((kRelativeRealization KI (paracompactOpens KI.toTop)).obj halfOpenPresheaf).hom y := by
    let s := (((RelativeRealization.homEquiv halfOpenPresheaf
        (RelativeRealization.obj halfOpenPresheaf) (𝟙 _)).app (op U₀)).app (op ⦋0⦌)) a
    have hy : s.val (⟨(0 : unitInterval), h0⟩, StdSimplex.single 0) = y :=
      RelativeRealization.homEquiv_apply halfOpenPresheaf
        (RelativeRealization.obj halfOpenPresheaf) (𝟙 _) U₀ ⦋0⦌ a
        (⟨(0 : unitInterval), h0⟩, StdSimplex.single 0)
    have hp : kMap ((kRelativeRealization KI (paracompactOpens KI.toTop)).obj halfOpenPresheaf).hom y =
        (0 : unitInterval) := by
      rw [← hy]
      exact s.property (⟨(0 : unitInterval), h0⟩, StdSimplex.single 0)
    exact unitInterval.symm_one.trans hp.symm
  exact ⟨⟨((1 : unitInterval), y), hcond⟩, rfl⟩

/-- The tensor–product homeomorphism `I ⊗ Δ[1] ≃ₜ I ×ₖ |Δ[1]|` separates moving points. -/
theorem kTensorProdHomeo_interval_nonconstant :
    kTensorProdHomeo KI (Δ[1] : SSet.{0})
        (OverTensor.ι (Over.mk (𝟙 KI.toTop)) (Δ[1] : SSet.{0}) ⦋0⦌
          (stdSimplex.obj₀Equiv.symm 0) ((0 : unitInterval), StdSimplex.single 0)) ≠
      kTensorProdHomeo KI (Δ[1] : SSet.{0})
        (OverTensor.ι (Over.mk (𝟙 KI.toTop)) (Δ[1] : SSet.{0}) ⦋0⦌
          (stdSimplex.obj₀Equiv.symm 1) ((1 : unitInterval), StdSimplex.single 0)) := by
  intro h
  rw [← kProdToTensor_apply KI (Δ[1] : SSet.{0}) (0 : unitInterval),
    ← kProdToTensor_apply KI (Δ[1] : SSet.{0}) (1 : unitInterval)] at h
  have h0 : kTensorProdHomeo KI (Δ[1] : SSet.{0})
      (kMap (kProdToTensor KI (Δ[1] : SSet.{0}))
        ((0 : unitInterval), realizationPoint (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (StdSimplex.single 0))) =
      ((0 : unitInterval), realizationPoint (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (StdSimplex.single 0)) :=
    congrArg (fun g : kProd KI (kToTop (Δ[1] : SSet.{0})) ⟶ _ ↦ kMap g _)
      (kTensorProdIso KI (Δ[1] : SSet.{0})).inv_hom_id
  have h1 : kTensorProdHomeo KI (Δ[1] : SSet.{0})
      (kMap (kProdToTensor KI (Δ[1] : SSet.{0}))
        ((1 : unitInterval), realizationPoint (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (StdSimplex.single 0))) =
      ((1 : unitInterval), realizationPoint (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (StdSimplex.single 0)) :=
    congrArg (fun g : kProd KI (kToTop (Δ[1] : SSet.{0})) ⟶ _ ↦ kMap g _)
      (kTensorProdIso KI (Δ[1] : SSet.{0})).inv_hom_id
  rw [h0, h1] at h
  have hval := congrArg (fun p : kProd KI (kToTop (Δ[1] : SSet.{0})) ↦ ((p : unitInterval × _).1 : ℝ)) h
  norm_num at hval

/-- Concrete scope-boundary witness: `ArensFort` is paracompact Hausdorff but not a k-space. -/
theorem arensFort_scope_witness :
    ParacompactSpace ArensFort ∧ T2Space ArensFort ∧ ¬ UCompactlyGeneratedSpace.{0} ArensFort :=
  ⟨inferInstance, inferInstance, ArensFort.not_uCompactlyGeneratedSpace⟩

end

end HigherToposTheory.Examples.KSpaceRelativeRealization

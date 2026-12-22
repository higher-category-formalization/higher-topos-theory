module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerRealization
import all HigherToposTheory.Chapter1.SimplicialModelCriterion
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# A test on the cosimplicial objects in the Dugger presentation

The target in HTT A.3.6.15 need not be simplicial. For each frame it
suffices to check the boundary inclusions and the projections to degree
zero. We use the finite face induction of the simplicial model criterion
but apply it to an ordinary left adjoint, not to an enriched tensor.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

variable {C : Type u} [SmallCategory C] {M : Type v} [Category.{u} M]
  (F : C × SimplexCategory ⥤ M) [HasColimits.{u} M]

/-- This is the Kan extension unit, natural in all simplex operators. -/
def frameIso (c : C) : Prod.sectR c SimplexCategory ⋙ F ≅
    stdSimplex.{u} ⋙ fiberRealization F c :=
  letI := hasColimitsOfSizeShrink.{0,u,u,u} M
  let α := uliftYoneda.{u}.leftKanExtensionUnit (Prod.sectR c SimplexCategory ⋙ F)
  letI : IsIso α := ((Presheaf.isLeftKanExtension_along_uliftYoneda_iff.{u} α).1
    inferInstance).1
  let e := asIso α
  e

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

variable [ModelCategory M]

open CategoryTheory.Prod in
theorem frameProjection_iff (c : C) (n : ℕ) :
    WeakEquivalence (F.map (𝟙 c ×ₘ SimplexCategory.isTerminalZero.from ⦋n⦌)) ↔
    WeakEquivalence ((fiberRealization F c).map
      (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))) := by
  let f := SimplexCategory.isTerminalZero.from ⦋n⦌
  rw [show stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) = stdSimplex.map f from
    stdSimplex.isTerminalObj₀.hom_ext _ _, weakEquivalence_iff, weakEquivalence_iff]
  exact (weakEquivalences M).arrow_mk_iso_iff (Arrow.isoMk ((frameIso F c).app ⦋n⦌)
    ((frameIso F c).app ⦋0⦌) ((frameIso F c).hom.naturality f).symm)

private theorem map_mono_of_boundary (c : C)
    (hi : ∀ ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
      cofibrations M ((fiberRealization F c).map i))
    {K H : SSet.{u}} (i : K ⟶ H) [Mono i] :
    cofibrations M ((fiberRealization F c).map i) := by
  rw [← trivialFibrations_llp]
  intro X Y p hp
  apply ((fiberAdjunction F c).hasLiftingProperty_iff i p).2
  have h : cofibrations SSet.{u} i := show Mono i from inferInstance
  rw [← trivialFibrations_llp, ← boundary_rlp] at h
  apply h
  intro A B j hj
  exact ((fiberAdjunction F c).hasLiftingProperty_iff j p).1
    (hasLiftingProperty_of_wfs _ _ (hi j hj) hp)

omit [HasColimits M] in
private theorem map_horn (L : SSet.{u} ⥤ M) [L.IsLeftAdjoint]
    (hm : ∀ ⦃K H : SSet.{u}⦄ (i : K ⟶ H) [Mono i], cofibrations M (L.map i))
    (hΔ : ∀ n : ℕ, WeakEquivalence (L.map (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))))
    {n : ℕ} (i : Fin (n + 2)) : trivialCofibrations M (L.map Λ[n + 1, i].ι) := by
  classical
  let pt (K : SSet.{u}) := L.map (stdSimplex.isTerminalObj₀.from K)
  have fac {K H : SSet.{u}} (f : K ⟶ H) : L.map f ≫ pt H = pt K :=
    (L.map_comp ..).symm.trans (congrArg L.map (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hpt (n : ℕ) : weakEquivalences M (pt Δ[n]) := (weakEquivalence_iff _).1 (hΔ n)
  refine ⟨hm _, (weakEquivalences M).of_postcomp _ _ (hpt (n + 1)) ?_⟩
  rw [fac]
  let S : Finset (Finset (Fin (n + 2))) := (Finset.univ.erase i).image (fun j ↦ {j}ᶜ)
  have hs : S.Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨{j}ᶜ, Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩⟩
  have he : S.sup stdSimplex.face = Λ[n + 1, i] := by
    rw [show S = _ from rfl, Finset.sup_image, Finset.sup_eq_iSup, horn_eq_iSup]
    simp [iSup_subtype]
  rw [← he]
  refine SimplicialTensorCotensor.good_faceSup (fun A ↦ weakEquivalences M (pt A.toSSet))
    (i ∈ ·) ?_ (fun a b ha hb ↦ Finset.mem_inter.mpr ⟨ha, hb⟩) ?_ S hs ?_
  · intro a ha
    let e := SimplicialTensorCotensor.simplexFaceIso.{u} ⟨i, ha⟩
    apply (weakEquivalences M).of_precomp (L.map e.hom) _ (mem_weakEquivalences _)
    rw [fac]
    exact hpt _
  · intro A B hA hB hAB
    let k := Subcomplex.homOfLE (show A ⊓ B ≤ A from inf_le_left)
    let l := Subcomplex.homOfLE (show B ≤ A ⊔ B from le_sup_right)
    have hk : trivialCofibrations M (L.map k) :=
      ⟨hm k, (weakEquivalences M).of_postcomp _ _ hA (by rw [fac]; exact hAB)⟩
    let sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
    have hl : trivialCofibrations M (L.map l) :=
      (trivialCofibrations M).of_isPushout (sq.isPushout.flip.map L) hk
    exact (weakEquivalences M).of_precomp _ _ hl.2 (by rw [fac]; exact hB)
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    simpa [eq_comm] using (Finset.mem_erase.mp hj).1

open CategoryTheory.Prod in
/-- The full projective Quillen condition, using only boundaries and the
maps in the original cosimplicial objects to their terms in degree zero. -/
theorem isQuillenAdjunction_iff_frames :
    IsQuillenAdjunction (adjunction F) ↔
      (∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
        cofibrations M ((fiberRealization F c).map i)) ∧
      (∀ (c : C) (n : ℕ), WeakEquivalence
        (F.map (𝟙 c ×ₘ SimplexCategory.isTerminalZero.from ⦋n⦌))) := by
  rw [isQuillenAdjunction_iff]
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨hi, fun c n ↦ (frameProjection_iff F c n).2 ?_⟩
    let L := fiberRealization F c
    let j : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const _ _ 0)
    have sec : j ≫ stdSimplex.isTerminalObj₀.from Δ[n] = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    let : Mono j := mono_of_mono_fac sec
    have hj' : anodyneExtensions j :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2
        ⟨inferInstance, simplicialGeometricWeakEquivalences_stdSimplex j⟩
    have ht : trivialCofibrations M (L.map j) := by
      rw [← fibrations_llp]
      intro X Y p hp
      apply ((fiberAdjunction F c).hasLiftingProperty_iff j p).2
      apply hj'
      change modelCategoryQuillen.J.rlp _
      intro A B k hk
      exact ((fiberAdjunction F c).hasLiftingProperty_iff k p).1
        (hasLiftingProperty_of_wfs _ _ (hj c k hk) hp)
    have : WeakEquivalence (L.map j) := (weakEquivalence_iff _).2 ht.2
    exact weakEquivalence_of_precomp_of_fac (f := L.map j) (fg := 𝟙 _)
      ((L.map_comp ..).symm.trans ((congrArg L.map sec).trans (L.map_id _)))
  · rintro ⟨hi, hΔ⟩
    refine ⟨hi, ?_⟩
    intro c K H i hj
    let := (fiberAdjunction F c).isLeftAdjoint
    simp only [modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨j⟩⟩ := hj
    exact map_horn (fiberRealization F c) (fun _ _ k _ ↦ map_mono_of_boundary F c (hi c) k)
      (fun k ↦ (frameProjection_iff F c k).1 (hΔ c k)) j

end

end HigherToposTheory.WeakExponentialLimit.Dugger

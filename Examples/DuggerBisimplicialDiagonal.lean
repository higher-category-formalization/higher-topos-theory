module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

/-!
# Moving bisimplicial diagonal example

Include a horizontally moving interval tensored with the `0`-horn of `Δ[1]`
into the product of a horizontally moving interval with a vertically moving
interval. The target moves in both simplicial directions, the inclusion is not
surjective on diagonal vertices, and `bisimplicialDiagonal_map_weakEquivalence`
shows that the induced map on diagonals is a weak equivalence.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory HomotopicalAlgebra
open Opposite SimplexCategory SSet
open LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerBisimplicialDiagonalExample

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev H : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (simplicialSpaceExternalProduct.obj Δ[1]).obj Δ[0]

private abbrev V₀ : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (Λ[1, (0 : Fin 2)] : SSet.{0})

private abbrev V : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj Δ[1]

private abbrev X₀ : SimplexCategoryᵒᵖ ⥤ SSet.{0} := H ⊗ V₀

private abbrev X : SimplexCategoryᵒᵖ ⥤ SSet.{0} := H ⊗ V

private def i : X₀ ⟶ X :=
  H ◁ (Functor.const SimplexCategoryᵒᵖ).map (SSet.horn.{0} 1 (0 : Fin 2)).ι

private def x : (X.obj (op ⦋1⦌)).obj (op ⦋1⦌) :=
  ((stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)),
   stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

private theorem moving :
    ((X.obj (op ⦋1⦌)).δ (0 : Fin 2) x ≠ (X.obj (op ⦋1⦌)).δ (1 : Fin 2) x) ∧
    (((X.map (δ (0 : Fin 2)).op).app (op ⦋1⦌)) x ≠
      ((X.map (δ (1 : Fin 2)).op).app (op ⦋1⦌)) x) ∧
    ¬ Epi (bisimplicialDiagonal.map i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have h : stdSimplex.objEquiv ((Δ[1] : SSet.{0}).δ (0 : Fin 2)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      stdSimplex.objEquiv ((Δ[1] : SSet.{0}).δ (1 : Fin 2)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :=
      congrArg (fun z : (X.obj (op ⦋1⦌)).obj (op ⦋0⦌) ↦ stdSimplex.objEquiv z.2) e
    change δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌ at h
    rw [Category.comp_id, Category.comp_id] at h
    exact zero_ne_one (δ_injective h)
  · intro e
    have h : stdSimplex.objEquiv ((Δ[1] : SSet.{0}).δ (0 : Fin 2)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      stdSimplex.objEquiv ((Δ[1] : SSet.{0}).δ (1 : Fin 2)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :=
      congrArg (fun z : (X.obj (op ⦋0⦌)).obj (op ⦋1⦌) ↦ stdSimplex.objEquiv z.1.1) e
    change δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌ at h
    rw [Category.comp_id, Category.comp_id] at h
    exact zero_ne_one (δ_injective h)
  · intro hepi
    have h0 : Epi ((bisimplicialDiagonal.map i).app (op ⦋0⦌)) :=
      inferInstance
    rw [CategoryTheory.epi_iff_surjective] at h0
    let u₀ : (bisimplicialDiagonal.obj H).obj (op ⦋0⦌) :=
      (stdSimplex.objEquiv.symm (δ (1 : Fin 2)), stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    let v₁ : (bisimplicialDiagonal.obj X).obj (op ⦋0⦌) :=
      (u₀, stdSimplex.objEquiv.symm (δ (0 : Fin 2)))
    obtain ⟨w, hw⟩ := h0 v₁
    have hmem : stdSimplex.objEquiv.symm (δ (0 : Fin 2)) ∈
        (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      have hsnd : w.2.val = stdSimplex.objEquiv.symm (δ (0 : Fin 2)) :=
        congrArg Prod.snd hw
      exact hsnd ▸ w.2.property
    rw [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
    obtain ⟨⟨k, hne⟩, hface⟩ := hmem
    have hk0 : k ≠ 0 := by simpa using hne
    rw [stdSimplex.mem_face_iff] at hface
    have h := hface 0
    simp only [Finset.mem_compl, Finset.mem_singleton] at h
    fin_cases k
    · exact hk0 rfl
    · exact h rfl

private theorem diagonal_weakEquivalence :
    WeakEquivalence (bisimplicialDiagonal.map i) := by
  apply bisimplicialDiagonal_map_weakEquivalence
  intro m
  let h01 := (SSet.horn.{0} 1 (0 : Fin 2)).ι
  have hJ : modelCategoryQuillen.J.{0} h01 :=
    SSet.modelCategoryQuillen.horn_ι_mem_J 1 0
  have htrivHorn : trivialCofibrations SSet.{0} h01 := by
    rw [← fibrations_llp]
    intro U W q hq
    exact ((SSet.modelCategoryQuillen.fibration_iff q).1 ((fibration_iff q).2 hq)) _ hJ
  have hweHorn : WeakEquivalence h01 := (weakEquivalence_iff _).2 htrivHorn.2
  have hcHorn : Cofibration h01 := (cofibration_iff _).2 htrivHorn.1
  let A := H.obj m
  have hA : Cofibration (initial.to A) :=
    (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) (initial.to A) h01
  have htriv := (kanQuillen_cartesian_pushoutProduct P hA hcHorn).2 (Or.inr hweHorn)
  have hiso₁ : IsInitial ((⊥_ SSet.{0}) ⊗ (Δ[1] : SSet.{0})) :=
    initialIsInitial.isInitialObj ((curriedTensor SSet.{0}).flip.obj Δ[1]) _
  have hiso₀ : IsInitial ((⊥_ SSet.{0}) ⊗ (Λ[1, (0 : Fin 2)] : SSet.{0})) :=
    initialIsInitial.isInitialObj ((curriedTensor SSet.{0}).flip.obj _) _
  have hf : IsIso (((curriedTensor SSet.{0}).obj (⊥_ SSet.{0})).map h01) :=
    ⟨hiso₁.to _, hiso₀.hom_ext _ _, hiso₁.hom_ext _ _⟩
  have hpushIso : IsIso P.inl := P.isPushout.flip.isIso_inr_of_isIso
  have heq : P.inl ≫ P.ι = i.app m := P.inl_ι
  rw [← heq]
  have : WeakEquivalence P.ι := (weakEquivalence_iff _).2 htriv.2
  exact (weakEquivalence_precomp_iff P.inl P.ι).2 inferInstance

end

end DuggerBisimplicialDiagonalExample

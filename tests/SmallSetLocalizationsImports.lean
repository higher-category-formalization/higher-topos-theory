module

import HigherToposTheory.Chapter5.SmallSetLocalizations

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open LocalEquivalences

-- Two small sets of morphisms with the same local objects generate the same strongly saturated
-- class, as stated after HTT Proposition 5.5.4.15.
example {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (S T : Set ((Δ[1] : SSet.{u + 1}) ⟶ D)) [Small.{u} S] [Small.{u} T]
    (h : ∀ z, IsLocal S z ↔ IsLocal T z) :
    stronglySaturatedClosure.{u + 1, u} S = stronglySaturatedClosure.{u + 1, u} T := by
  ext f
  rw [← hD.isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u} S,
    ← hD.isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u} T,
    isLocalEquivalence_iff_nativePrecomposition, isLocalEquivalence_iff_nativePrecomposition]
  refine forall_congr' fun z ↦ ?_
  rw [← isLocal_iff_nativePrecomposition, ← isLocal_iff_nativePrecomposition, h z]

-- A reflector exists, and it inverts exactly the generated class.
example {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ D)) [Small.{u} S] :
    ∃ L : D ⟶ (fullSubcategory D (fun x ↦ IsLocal S (HomotopyCategory.objEquiv x)) : SSet.{u + 1}),
      ∀ f, f ∈ stronglySaturatedClosure.{u + 1, u} S ↔ IsEquivalenceEdge (f ≫ L) := by
  obtain ⟨L, hL⟩ := hD.isReflectiveSubcategory_isLocal.{u + 1, u} S
  refine ⟨L, fun f ↦ ?_⟩
  rw [← hD.isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u} S,
    isLocalEquivalence_iff_isEquivalenceEdge_comp_reflector hL]

end HigherToposTheory

module

import HigherToposTheory.Chapter5.UnboundedCocompletionObstruction

/-!
# Examples and counterexamples for unbounded shape classes (HTT Corollary 5.3.6.10)

Concrete witnesses in universe `u + 1` (the universe of large ∞-categories `Ĉat_∞`) showing why a
cardinal bound on the class of shapes `𝒦'` is necessary in HTT Corollary 5.3.6.10:

1. For every cardinal `κ : Cardinal.{u + 1}` (here `κ = ℵ₀`), `nerve (BoundedInj κ)` is a large
   quasicategory admitting colimits indexed by every `(u + 1)`-small filtered simplicial set.
2. For `𝒦' = IsFiltered` on `SSet.{u + 1}`, the countable category `nerve FinInj.{u + 1}` admits
   no free `𝒦'`-cocompletion in `SSet.{u + 1}`, and the inclusion
   `catInfinityColimit IsFiltered ⟶ catInfinityColimit ⊥` admits no quasicategory left adjoint.
3. The same failure holds for the strictly smaller class of nerves of `(u + 1)`-small directed
   posets `{nerve (Finset α) | α : Type (u + 1)}`.
4. By Freyd's theorem for quasicategories (`subsingleton_hom_of_admitsAllColimits`),
   `nerve FinInj.{u + 1}` does not admit all `(u + 1)`-small colimits, witnessed by two distinct
   embeddings `Fin 1 ↪ Fin 2` in its homotopy category.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.UnboundedCocompletionObstruction

namespace UnboundedCocompletionObstructionExamples

universe u

/-- `nerve (BoundedInj ℵ₀)` in `SSet.{u + 1}` admits all `(u + 1)`-small filtered colimits. -/
example : AdmitsColimitsIndexedBy (fun K : SSet.{u + 1} ↦ IsFiltered K)
    (nerve (BoundedInj (Cardinal.aleph0.{u + 1}))) :=
  fun _ hK d ↦ BoundedInj.admitsColimitsIndexedBy_filtered Cardinal.aleph0.{u + 1} hK d

/-- `nerve FinInj.{u + 1}` has no free `IsFiltered`-cocompletion in `SSet.{u + 1}` (with no
colimits required to be preserved, `colimitDiagramsIndexedBy ⊥ = ∅`). -/
example : ¬ ∃ (P : SSet.{u + 1}) (j : nerve FinInj.{u + 1} ⟶ P),
    IsFreeCocompletion (fun K : SSet.{u + 1} ↦ IsFiltered K)
      (colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u + 1}) (nerve FinInj.{u + 1})) j := by
  have hEmpty : colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u + 1}) (nerve FinInj.{u + 1}) =
      ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ h ↦ h.1
  rw [hEmpty]
  exact not_exists_isFreeCocompletion_finInj (fun _ h ↦ h) isFiltered_nerve_finset

/-- In `Ĉat_∞` (quasicategories in `SSet.{u + 1}`), the inclusion of ∞-categories with all
`(u + 1)`-small filtered colimits into all ∞-categories admits no quasicategory left adjoint. -/
example : ¬ ∃ L : catInfinityColimit (⊥ : ObjectProperty SSet.{u + 1}) ⟶
      catInfinityColimit (fun K : SSet.{u + 1} ↦ IsFiltered K),
    IsQuasicategoryLeftAdjoint L
      (catInfinityColimitInclusion (bot_le : ⊥ ≤ fun K : SSet.{u + 1} ↦ IsFiltered K)) :=
  not_exists_leftAdjoint_catInfinityColimitInclusion_filtered.{u + 1}

/-- The same obstruction holds for the smaller unbounded class of nerves of `(u + 1)`-small
directed posets `Finset α`. -/
example : ¬ ∃ L : catInfinityColimit (⊥ : ObjectProperty SSet.{u + 1}) ⟶
      catInfinityColimit (fun K : SSet.{u + 1} ↦ ∃ α : Type (u + 1), K = nerve (Finset α)),
    IsQuasicategoryLeftAdjoint L
      (catInfinityColimitInclusion
        (bot_le : ⊥ ≤ fun K : SSet.{u + 1} ↦ ∃ α : Type (u + 1), K = nerve (Finset α))) := by
  refine not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered ?_ (fun α ↦ ⟨α, rfl⟩)
  rintro K ⟨α, rfl⟩
  exact isFiltered_nerve_finset α

/-- By Freyd's theorem for quasicategories, `nerve FinInj.{u + 1}` does not admit all
`(u + 1)`-small colimits, because its homotopy category is not thin (`Fin 1 ↪ Fin 2` has two
distinct embeddings `0 ↦ 0` and `0 ↦ 1`). -/
example : ¬ AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet.{u + 1}) (nerve FinInj.{u + 1}) := by
  intro hAdm
  let x : FinInj.{u + 1} := ⟨ULift.up 1⟩
  let y : FinInj.{u + 1} := ⟨ULift.up 2⟩
  have hSub := subsingleton_hom_of_admitsAllColimits hAdm
    (SSet.HomotopyCategory.mk (nerveEquiv.symm x))
    (SSet.HomotopyCategory.mk (nerveEquiv.symm y))
  let F : (nerve FinInj.{u + 1}).HomotopyCategory ⥤ FinInj.{u + 1} :=
    SSet.Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj (nerve FinInj.{u + 1})))
  let f₁ : x ⟶ y := ULift.up ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  let f₂ : x ⟶ y := ULift.up ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
  have hEq : SSet.HomotopyCategory.homMk (nerve.edgeMk f₁) =
      SSet.HomotopyCategory.homMk (nerve.edgeMk f₂) := hSub.elim _ _
  have hMap := congrArg F.map hEq
  have h1 : F.map (SSet.HomotopyCategory.homMk (nerve.edgeMk f₁)) = f₁ :=
    (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
      (nerve.homEquiv_edgeMk f₁)
  have h2 : F.map (SSet.HomotopyCategory.homMk (nerve.edgeMk f₂)) = f₂ :=
    (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
      (nerve.homEquiv_edgeMk f₂)
  rw [h1, h2] at hMap
  have hVal := congrArg (fun m : x ⟶ y ↦ (m.down 0).val) hMap
  exact absurd hVal (by decide)

end UnboundedCocompletionObstructionExamples

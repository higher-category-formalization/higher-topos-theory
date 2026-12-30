module

import HigherToposTheory.Chapter6.LocalModelStructure.Main

/-!
# The local model structure of HTT Proposition 6.5.2.1

1. On any small site, the `ω`-step Kan replacement `F ⟶ arrowHornColim (Arrow.mk (terminal.from F))`
   of an arbitrary simplicial presheaf is a weak equivalence of the local model structure with a
   pointwise Kan target.
2. On the poset `ℕ` with the topology `⊤` (every sieve covers, so the empty family covers every
   object), the map from the empty simplicial presheaf to the moving presheaf
   `n ↦ Hom(n, 3)` (discrete, nonempty exactly for `n ≤ 3`) is a weak equivalence of the local
   model structure, although its component at `0` has empty source and nonempty target.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite
open scoped Simplicial
open HigherToposTheory HigherToposTheory.LocalModelStructure

namespace HigherToposTheoryExamples.JardineLocalModelStructure

universe u

/-- The Kan replacement of an arbitrary simplicial presheaf is a weak equivalence of the local
model structure, and its target is pointwise a Kan complex. -/
example {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    letI := diagramSimplicialEnrichment Cᵒᵖ
    ∃ M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}), letI := M
      cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u} ∧
      IsLeftProper (Cᵒᵖ ⥤ SSet.{u}) ∧ IsSimplicialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}) ∧
      ∀ F : Cᵒᵖ ⥤ SSet.{u},
        WeakEquivalence (arrowHornInfIncl (Arrow.mk (terminal.from F))) ∧
        ∀ c, ((arrowHornColim (Arrow.mk (terminal.from F))).obj c).KanComplex := by
  obtain ⟨M, hc, hw, hLP, -, hS⟩ := exists_localModelStructure J
  refine ⟨M, hc, hLP, hS, fun F ↦ ⟨?_, kanComplex_arrowHornColim_terminal F⟩⟩
  rw [weakEquivalence_iff, hw]
  exact isLocalEquivalence_of_anodyne J _ (anodyne_arrowHornInfIncl _)

/-- For the topology `⊤`, every morphism is a local equivalence: the empty family generates a
covering sieve of every object. -/
theorem isLocalEquivalence_top {C : Type u} [SmallCategory C] {F G : Cᵒᵖ ⥤ SSet.{u}}
    (f : F ⟶ G) : IsLocalEquivalence (⊤ : GrothendieckTopology C) f :=
  fun _ _ _ _ _ ↦ ⟨⊥, GrothendieckTopology.top_covering, fun _ _ h ↦ h.elim⟩

/-- The discrete simplicial presheaf `n ↦ Hom(n, 3)` on `ℕ`. -/
abbrev belowThree : ℕᵒᵖ ⥤ SSet.{0} :=
  yoneda.obj (3 : ℕ) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Its value at `0` is nonempty, while its value at `4` is empty: the presheaf moves. -/
example : Nonempty ((belowThree.obj (op 0)).obj (op ⦋0⦌)) ∧
    IsEmpty ((belowThree.obj (op 4)).obj (op ⦋0⦌)) :=
  ⟨⟨homOfLE (by decide)⟩, ⟨fun h ↦ absurd (leOfHom h) (by decide)⟩⟩

/-- In the local model structure for `(ℕ, ⊤)`, the map from the empty simplicial presheaf to
`belowThree` is a weak equivalence. -/
example :
    letI : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    ∃ M : ModelCategory (ℕᵒᵖ ⥤ SSet.{0}), letI := M
      cofibrations (ℕᵒᵖ ⥤ SSet.{0}) = injectiveCofibrations ℕᵒᵖ SSet.{0} ∧
      WeakEquivalence (initial.to belowThree) := by
  obtain ⟨M, hc, hw, -⟩ := exists_localModelStructure (⊤ : GrothendieckTopology ℕ)
  refine ⟨M, hc, ?_⟩
  rw [weakEquivalence_iff, hw]
  exact isLocalEquivalence_top _

end HigherToposTheoryExamples.JardineLocalModelStructure

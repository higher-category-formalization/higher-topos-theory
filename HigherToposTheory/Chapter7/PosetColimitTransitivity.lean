module

public import HigherToposTheory.Chapter7.PosetConeCofinality

import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Transitivity of colimits over subsets of a partially ordered set

Let `F` be a diagram on the opposite of a partially ordered set `P`, and let `Q₀ ⊆ Q₁` be sets of
elements of `P`. If `F(a)` is the colimit of `F` over the elements of `Q₀` above `a`, for every `a`
in `Q₁`, then colimits over `Q₀` and over `Q₁` agree. This is the transitivity of left Kan
extensions ([HTT Proposition 4.3.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=295)) in
terms of the cocones `posetCocone`. The statement for limits is
`isLimitDiagram_posetCone_iff_of_middle`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {P : Type u} [PartialOrder P] {C : SSet.{u}} [C.Quasicategory]

private theorem isColimitDiagram_posetCocone_of_middle {Q₀ Q₁ : P → Prop}
    (hQ : ∀ a, Q₀ a → Q₁ a) (F : nerve Pᵒᵖ ⟶ C)
    (hmid : ∀ a, Q₁ a → IsColimitDiagram (posetCocone Q₀ a ≫ F)) (u : P) :
    IsColimitDiagram (posetCocone Q₁ u ≫ F) ↔ IsColimitDiagram (posetCocone Q₀ u ≫ F) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let p := terminal.from C
  let : InnerFibration p := (quasicategory_iff_innerFibration C).1 inferInstance
  -- The restriction of `F` to `Q₁` is a left Kan extension of its restriction to `Q₀`.
  let f : posetSub Q₁ →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let G : nerve (posetSub Q₁)ᵒᵖ ⟶ C := nerveMap f.monotone.functor.op ≫ F
  have hSub : IsPointwiseRelativeLeftKanExtension
      (posetObjProp (fun v : posetSub Q₁ ↦ Q₀ v.1)) ((fullSubcategory _ _).ι ≫ G) p
      (terminal.from _) G := by
    refine ⟨rfl, terminal.hom_ext _ _, fun x ↦ ?_⟩
    obtain ⟨v, rfl⟩ := nerveVertex_surjective x
    refine (FullInclusionKanExtension.absolute_iff_relative _).2
      ((isColimitDiagram_inducedCommaCone_iff_posetCocone _ G v.unop).2 ?_)
    exact (isColimitDiagram_posetCocone_comp_iff_of_embedding f id F (fun _ _ ↦ Iff.rfl)
      fun b _ hb ↦ ⟨⟨b, hQ b hb⟩, rfl⟩).2 (hmid v.unop.1 v.unop.2)
  let e := posetFullIso Q₁
  have he : e.inv ≫ G = (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι ≫ F := by
    rw [Iso.inv_comp_eq, ← Category.assoc, posetFullIso_hom_ι]
    rfl
  have h₁ := isPointwiseRelativeLeftKanExtension_of_iso e
    (posetObjProp (fun v : posetSub Q₁ ↦ Q₀ v.1))
    ((posetObjProp Q₀).inverseImage
      (mapHomotopyCategory (fullSubcategory (nerve Pᵒᵖ) (posetObjProp Q₁)).ι))
    (fun _ ↦ Iff.rfl) p (terminal.from _) G (terminal.hom_ext _ _) hSub
  rw [he] at h₁
  exact (isColimitDiagram_inducedCommaCone_iff_posetCocone Q₁ F u).symm.trans
    ((FullInclusionKanExtension.absolute_iff_relative _).symm.trans
      ((isRelativeColimitDiagram_inducedCommaCone_iff_of_middleExtension
        (P₀ := posetObjProp Q₀) (P₁ := posetObjProp Q₁) (fun _ hx ↦ hQ _ hx) F p h₁ _).trans
          ((FullInclusionKanExtension.absolute_iff_relative _).trans
            (isColimitDiagram_inducedCommaCone_iff_posetCocone Q₀ F u))))

/-- **Transitivity of colimits over subsets of a partially ordered set.** Let `Q₀` and `Q₁` be sets
of elements of `P` such that `Q₀` is contained in `Q₁` above `u`. Suppose that `F(a)` is the colimit
of `F` over the elements of `Q₀` above `a`, for every `a ≥ u` in `Q₁`. Then `F(u)` is the colimit of
`F` over the elements of `Q₁` above `u` if and only if it is the colimit over those of `Q₀`. -/
theorem isColimitDiagram_posetCocone_iff_of_middle (F : nerve Pᵒᵖ ⟶ C) {Q₀ Q₁ : P → Prop} {u : P}
    (hQ : ∀ a, u ≤ a → Q₀ a → Q₁ a)
    (hmid : ∀ a, u ≤ a → Q₁ a → IsColimitDiagram (posetCocone Q₀ a ≫ F)) :
    IsColimitDiagram (posetCocone Q₁ u ≫ F) ↔ IsColimitDiagram (posetCocone Q₀ u ≫ F) := by
  -- Restrict `F` to the elements above `u`.
  let R := { a : P // u ≤ a }
  let f : R →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let G := nerveMap f.monotone.functor.op ≫ F
  have h (Q : P → Prop) (a : R) : IsColimitDiagram (posetCocone (fun b : R ↦ Q b.1) a ≫ G) ↔
      IsColimitDiagram (posetCocone Q a.1 ≫ F) :=
    isColimitDiagram_posetCocone_comp_iff_of_embedding f id F (fun _ _ ↦ Iff.rfl) fun b hb _ ↦
      ⟨⟨b, a.2.trans hb⟩, rfl⟩
  exact (h Q₁ ⟨u, le_rfl⟩).symm.trans ((isColimitDiagram_posetCocone_of_middle
    (Q₀ := fun b : R ↦ Q₀ b.1) (Q₁ := fun b : R ↦ Q₁ b.1) (fun a ↦ hQ a.1 a.2) G
    (fun a ha ↦ (h Q₀ a).2 (hmid a.1 a.2 ha)) _).trans (h Q₀ ⟨u, le_rfl⟩))

end HigherToposTheory

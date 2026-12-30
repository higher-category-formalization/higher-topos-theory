module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerResolvedAdjunction
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerEdgeTests

/-!
# Detecting the derived counit by edges

Resolve a diagram containing the endpoints of the small detecting cofibrations.
The degree-zero lifting supplied by the derived counit gives an extension
which may disagree on the domain. A single edge over a constant simplex
rectifies this discrepancy. Only the relative extension of these edges
remains to be proved for a suitable diagram in HTT A.3.6.15 (p. 903).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

variable {M : Type v} [Category.{u} M] [ModelCategory M]

variable {C : Type u} [SmallCategory C] {Y : C ⥤ M} {F : C × SimplexCategory ⥤ M}
  (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y)

open CategoryTheory.Prod in
omit [ModelCategory M] in
theorem verticalEdges_of_boundary (c : C) {X Z : M} (f : X ⟶ Z)
    (h : HasLiftingProperty (boundary 1).ι (((singular F).map f).app (op c))) :
    VerticalEdges π c f := by
  intro x y e
  let p := ((singular F).map f).app (op c)
  let a := π.app (c, ⦋0⦌)
  let r := π.app (c, ⦋1⦌)
  let u : ((singular F).obj X).obj (op c) _⦋0⦌ := ULift.up (a ≫ x)
  let v : ((singular F).obj X).obj (op c) _⦋0⦌ := ULift.up (a ≫ y)
  let w : ((singular F).obj Z).obj (op c) _⦋1⦌ := ULift.up (r ≫ x ≫ f)
  obtain ⟨t, h₀, h₁, ht⟩ := fill_edge p h u v w (by
    apply ULift.down_injective
    change (a ≫ x) ≫ f = F.map (𝟙 c ×ₘ SimplexCategory.δ (1 : Fin 2)) ≫ r ≫ x ≫ f
    rw [← Category.assoc _ r, augmentation_face, Category.assoc]) (by
    apply ULift.down_injective
    change (a ≫ y) ≫ f = F.map (𝟙 c ×ₘ SimplexCategory.δ (0 : Fin 2)) ≫ r ≫ x ≫ f
    rw [← Category.assoc _ r, augmentation_face, Category.assoc, e])
  exact ⟨t.down, congrArg ULift.down h₀, congrArg ULift.down h₁, congrArg ULift.down ht⟩

section

variable [IsLocallyPresentable.{u} M] {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]
/-- Choose the small detecting family *before* choosing the indexing
category. On any enlargement and any Quillen resolution, homotopy density
is equivalent to the vertical-edge test, with no further detection or
higher-dimensional lifting assumptions. -/
theorem exists_densityTests (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M) :
    ∃ (ι : Type u) (D : ι → M), (∀ i, IsCofibrant (D i)) ∧
      ∀ {C : Type u} [SmallCategory C] (Y : C ⥤ M), (∀ i, ∃ c, Y.obj c = D i) →
      ∀ {F : C × SimplexCategory ⥤ M} (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
      (∀ j, trivialFibrations M (π.app j)) → IsQuillenAdjunction (adjunction F) →
      (HomotopyDense F ↔ ∀ (X : M) [IsFibrant X],
        let p := factorizationData (cofibrations _) (trivialFibrations _)
          (initial.to ((singular F).obj X))
        let d := factorizationData (trivialCofibrations _) (fibrations _)
          (derivedCounit F p.p)
        ∀ c, IsCofibrant (Y.obj c) → VerticalEdges π c d.p) := by
  obtain ⟨ι, D, hc, ht⟩ := exists_edgeTests hI hJ
  refine ⟨ι, D, hc, ?_⟩
  intro C _ Y hY F π hπ q
  constructor
  · intro hd X _ _ _ c _
    exact verticalEdges_of_boundary π c _ (((homotopyDense_iff_positive F q).1 hd).2 X c 0)
  · intro he
    let p (X : M) := factorizationData (cofibrations _) (trivialFibrations _)
      (initial.to ((singular F).obj X))
    apply (homotopyDense_iff_derivedCounit F q (fun X ↦ (p X).Z) (fun X ↦ (p X).p)
      (fun X ↦ (isCofibrant_iff_of_isInitial (p X).i initialIsInitial).2
        ((cofibration_iff _).2 (p X).hi)) (fun X ↦ (p X).hp)).2
    intro X _
    let d := factorizationData (trivialCofibrations _) (fibrations _) (derivedCounit F (p X).p)
    let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
    let : Fibration d.p := (fibration_iff _).2 d.hp
    rw [← d.fac, weakEquivalence_precomp_iff]
    apply ht Y hY π hπ d.p
    intro c hcof
    refine ⟨fun b ↦ ?_, he X c hcof⟩
    obtain ⟨l, hl⟩ := derivedCounit_lift_generator F π c (hπ _) (p X).p (p X).hp b
    exact ⟨l ≫ d.i, by rw [Category.assoc, d.fac, hl]⟩

end

end

end HigherToposTheory.WeakExponentialLimit.Dugger

module

import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
The top cocone and cone of moving poset diagrams, the realized cone of a
moving diagram, and the presentation obtained from the realization tests,
used for every model input at once.
-/

open CategoryTheory Limits Opposite HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.WeakExponentialLimit

noncomputable section

/-- A nonconstant diagram: `i ↦ 2 i` on `Fin 4`, valued in the order on `ℕ`. -/
private def doubling : Fin 4 ⥤ ℕ :=
  (show Monotone (fun i : Fin 4 ↦ 2 * (i : ℕ)) from fun _ _ h ↦ Nat.mul_le_mul_left 2 h).functor

/-- A contravariant one: `i ↦ 3 - i`. -/
private def reversing : (Fin 4)ᵒᵖ ⥤ ℕ where
  obj i := 3 - ((unop i : Fin 4) : ℕ)
  map f := homOfLE (Nat.sub_le_sub_left (leOfHom f.unop) 3)

example : (topCocone doubling).pt = 6 := rfl

example : (topCone reversing).pt = 0 := rfl

/-- The leg at `1` of the top cocone is the arrow `2 ≤ 6`. -/
example : (topCocone doubling).ι.app ⟨1, by decide⟩ = homOfLE (by decide : 2 ≤ 6) := rfl

/-- The base of the top cone at `1` is the value `2`. -/
example : ((belowTopInclusion (A := Fin 4)).op ⋙ reversing).obj (op ⟨1, by decide⟩) = 2 := rfl

universe u v w b s

/-- One presentation supplies the cone transfer of every model input. -/
example {A : Type u} [PartialOrder A] [OrderTop A] {M : Type v} [Category.{w} M]
    [ModelCategory M] [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    [IsLocallyPresentable.{s} M] {C : SSet.{max u v w b}}
    {r : ModelNerve.{v,w,max u b} M ⟶ C} (P : ModelPresentation.{u,v,w,b} r)
    (d d' : ModelDiagram A M) :
    ModelConeTransfer.{u,v,w,b} d r ∧ ModelConeTransfer.{u,v,w,b} d' r :=
  ⟨P.transfer d, P.transfer d'⟩

/-- The realized top cone of the moving contravariant diagram has the realized
diagram `i ↦ 3 - i` as its base. -/
example (r : ModelNerve.{0,0,0} ℕ ⟶ ModelNerve.{0,0,0} ℕ) :
    simplicialJoinInr (Δ[0] : SSet.{0}) (nerve (BelowTop (Fin 4))).op ≫
        realizeCone.{0,0,0} (topCone reversing) r =
      (nerveOpIso (BelowTop (Fin 4))).inv ≫
        realizeFunctor.{0,0,0} ((belowTopInclusion (A := Fin 4)).op ⋙ reversing) r :=
  realizeCone_inr _ _

/-- The realization tests give one presentation, hence the cone transfer of
every model input. -/
example {A : Type u} [PartialOrder A] [OrderTop A] {M : Type v} [Category.{w} M]
    [ModelCategory M] [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    [IsLocallyPresentable.{s} M] {C : SSet.{max u v w b}} [C.Quasicategory]
    {r : ModelNerve.{v,w,max u b} M ⟶ C}
    (inverts : ∀ ⦃x y : M⦄ (f : x ⟶ y), WeakEquivalence f →
      IsIso (HomotopyCategory.homMk
        (Edge.mk' (r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))))))
    (colimit : ∀ (J : Type u) [PartialOrder J] [HasColimitsOfShape J M] (F : J ⥤ M)
      (c : Cocone F), ProjectivelyCofibrant F → WeakEquivalence (colimit.desc F c) →
        IsColimitDiagram (realizeCocone.{v,w,max u b} (c.whisker lower.{u,max v w b}) r))
    (limit : ∀ (J : Type u) [PartialOrder J] [HasLimitsOfShape Jᵒᵖ M] (G : Jᵒᵖ ⥤ M)
      (c : Cone G), IsInjectivelyFibrant G →
        IsLimitDiagram (realizeCone.{v,w,max u b} (c.whisker (Functor.op lower.{u,max v w b})) r) →
          WeakEquivalence (limit.lift G c))
    (replacement : ∀ (J : Type u) [PartialOrder J] (G : Jᵒᵖ ⥤ M),
      Nonempty (InjectiveFibrantReplacement G))
    (d d' : ModelDiagram A M) :
    ModelConeTransfer.{u,v,w,b} d r ∧ ModelConeTransfer.{u,v,w,b} d' r :=
  let P := ModelPresentation.of_tests.{u,v,w,b} inverts colimit limit replacement
  ⟨P.transfer d, P.transfer d'⟩

/-- The replacement test holds for a combinatorial model category whose
generators live in the index universe. -/
example {M : Type v} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
    {I G : MorphismProperty M} [MorphismProperty.IsSmall.{u} I] [MorphismProperty.IsSmall.{u} G]
    (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M) :
    ∀ (J : Type u) [PartialOrder J] (F : Jᵒᵖ ⥤ M), Nonempty (InjectiveFibrantReplacement F) :=
  fun _ _ F ↦ exists_injectiveFibrantReplacement hI hG F

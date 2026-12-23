module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationDiagonalNaturality
public import HigherToposTheory.Chapter3.MarkedMixedRealizationHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def mixedDiagonalMarkingMap {A B : Arrow (SimplicialObject SSet.{u})} (f : A ⟶ B) :
    mixedDiagonalMarking A.hom ⟶ mixedDiagonalMarking B.hom where
  hom := markedBarDiagonalFunctor.map f.right
  map_mem {e} h := by
    rcases h with he | ⟨a, rfl⟩
    · exact Or.inl ((flatWeightedDiagonalMap f.right).map_mem he)
    · refine Or.inr ⟨a ≫ markedBarDiagonalFunctor.map f.left, ?_⟩
      change (a ≫ markedBarDiagonalFunctor.map f.left) ≫ markedBarDiagonalFunctor.map B.hom =
        (a ≫ markedBarDiagonalFunctor.map A.hom) ≫ markedBarDiagonalFunctor.map f.right
      have h := congrArg (fun k ↦ a ≫ markedBarDiagonalFunctor.map k) f.w
      rw [Category.assoc, Category.assoc, ← markedBarDiagonalFunctor.map_comp, ← markedBarDiagonalFunctor.map_comp]
      exact h

/-- Combine the two actual block realizations functorially, marking
outer-degenerate edges and all edges in the original core. -/
def mixedDiagonalMarkingFunctor : Arrow (SimplicialObject SSet.{u}) ⥤ MarkedSSet.{u} where
  obj A := mixedDiagonalMarking A.hom
  map f := mixedDiagonalMarkingMap f
  map_id A := MarkedSSet.hom_ext (markedBarDiagonalFunctor.map_id A.right)
  map_comp f g := MarkedSSet.hom_ext (markedBarDiagonalFunctor.map_comp f.right g.right)

/-- A map between actual homotopy pushouts is a weak equivalence
when the same span comparison is a weak equivalence at its three
objects. This uses the same cofibrant resolution on both sides. -/
theorem weakEquivalence_of_comparison_between_homotopyPushouts
    {M : Type u} [Category.{v} M] [ModelCategory M]
    {A B C P A' B' C' P' : M}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {l' : B' ⟶ P'} {r' : C' ⟶ P'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {p : P ⟶ P'}
    {s : CommSq f g l r} {s' : CommSq f' g' l' r'}
    (hs : IsHomotopyPushout s) (hs' : IsHomotopyPushout s')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c]
    (h₀ : f ≫ b = a ≫ f') (h₁ : g ≫ c = a ≫ g')
    (h₂ : l ≫ p = b ≫ l') (h₃ : r ≫ p = c ≫ r') : WeakEquivalence p := by
  let t := CofibrantSpanResolution.ofSpan f g
  let := t.weakEquivalence_π
  let := t.weakEquivalence_π₀
  let := t.weakEquivalence_π₁
  let t' : CofibrantSpanResolution f' g' := {
    apex := t.apex
    left := t.left
    right := t.right
    i := t.i
    j := t.j
    π := t.π ≫ a
    π₀ := t.π₀ ≫ b
    π₁ := t.π₁ ≫ c
    i_π₀ := by rw [← Category.assoc, t.i_π₀, Category.assoc, h₀, ← Category.assoc]
    j_π₁ := by rw [← Category.assoc, t.j_π₁, Category.assoc, h₁, ← Category.assoc]
    cofibration_i := t.cofibration_i
    cofibration_j := t.cofibration_j
    cofibrant_apex := t.cofibrant_apex
    weakEquivalence_π := inferInstance
    weakEquivalence_π₀ := inferInstance
    weakEquivalence_π₁ := inferInstance }
  have h : t.comparison s ≫ p = t'.comparison s' := by
    apply pushout.hom_ext
    · rw [← Category.assoc, CofibrantSpanResolution.inl_comparison]
      change (t.π₀ ≫ l) ≫ p = pushout.inl t'.i t'.j ≫ t'.comparison s'
      rw [CofibrantSpanResolution.inl_comparison, Category.assoc, h₂]
      exact (Category.assoc _ _ _).symm
    · rw [← Category.assoc, CofibrantSpanResolution.inr_comparison]
      change (t.π₁ ≫ r) ≫ p = pushout.inr t'.i t'.j ≫ t'.comparison s'
      rw [CofibrantSpanResolution.inr_comparison, Category.assoc, h₃]
      exact (Category.assoc _ _ _).symm
  let : WeakEquivalence (t.comparison s) := (isHomotopyPushout_iff _ t).1 hs
  let : WeakEquivalence (t'.comparison s') := (isHomotopyPushout_iff _ t').1 hs'
  exact weakEquivalence_of_precomp_of_fac h

private theorem allMarkedCofibrant [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = cofibrations) (X : MarkedSSet.{u}) :
    IsCofibrant X := by
  apply (isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial).2
  apply (cofibration_iff _).2
  rw [hC]
  let : MarkedSSet.forget.{u}.IsLeftAdjoint := sharpAdjunction.isLeftAdjoint
  exact (initialIsInitial.isInitialObj MarkedSSet.forget).mono_from _

/-- The literal core marking square is a homotopy pushout. This uses
the cofibration increasing the marking, whose underlying map is the
identity. -/
theorem isHomotopyPushout_mixedDiagonalMarking [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = cofibrations)
    {U X : SimplicialObject SSet.{u}} (j : U ⟶ X) :
    IsHomotopyPushout (isPushout_mixedDiagonalMarking j).toCommSq := by
  let h := isPushout_mixedDiagonalMarking j
  let : Cofibration (flatWeightedDiagonalToSharp U) :=
    (cofibration_iff _).2 (hC.symm ▸ (inferInstanceAs (Mono (𝟙 (markedBarDiagonalFunctor.obj U)))))
  have hf := isHomotopyPushout_of_isPushout h.flip
    (Or.inl ⟨allMarkedCofibrant hC _, allMarkedCofibrant hC _⟩)
  let S := CofibrantSpanResolution.ofSpan (flatWeightedDiagonalToSharp U) (flatWeightedDiagonalMap j)
  let S' : CofibrantSpanResolution (flatWeightedDiagonalMap j) (flatWeightedDiagonalToSharp U) := {
    apex := S.apex
    left := S.right
    right := S.left
    i := S.j
    j := S.i
    π := S.π
    π₀ := S.π₁
    π₁ := S.π₀
    i_π₀ := S.j_π₁
    j_π₁ := S.i_π₀
    cofibrant_apex := S.cofibrant_apex
    cofibration_i := S.cofibration_j
    cofibration_j := S.cofibration_i
    weakEquivalence_π := S.weakEquivalence_π
    weakEquivalence_π₀ := S.weakEquivalence_π₁
    weakEquivalence_π₁ := S.weakEquivalence_π₀ }
  let : WeakEquivalence (S'.comparison h.flip.toCommSq) := (isHomotopyPushout_iff _ S').1 hf
  have hcomp : (pushoutSymmetry S.i S.j).hom ≫ S'.comparison h.flip.toCommSq = S.comparison h.toCommSq := by
    apply pushout.hom_ext
    · rw [← Category.assoc, inl_comp_pushoutSymmetry_hom, CofibrantSpanResolution.inl_comparison]
      exact CofibrantSpanResolution.inr_comparison S' h.flip.toCommSq
    · rw [← Category.assoc, inr_comp_pushoutSymmetry_hom, CofibrantSpanResolution.inr_comparison]
      exact CofibrantSpanResolution.inl_comparison S' h.flip.toCommSq
  exact (isHomotopyPushout_iff _ S).2 (hcomp ▸ inferInstance)

end

end HigherToposTheory.MarkedSSet

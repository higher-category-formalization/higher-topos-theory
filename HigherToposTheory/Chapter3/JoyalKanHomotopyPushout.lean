module

public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import all HigherToposTheory.Chapter1.HomotopyPushout
import all HigherToposTheory.Chapter3.ContravariantKanSliceComparison

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty SSet

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem geometricWeakEquivalence_of_joyalWeakEquivalence {A B : SSet.{u}} (k : A ⟶ B)
    (h : let := joyalModelCategory.{u}; WeakEquivalence k) :
    simplicialGeometricWeakEquivalences k := by
  let := joyalModelCategory.{u}
  have hw := (weakEquivalence_iff _).1 h
  rw [joyalModelCategory_classes.{u}.2.1] at hw
  exact simplicialGeometricWeakEquivalences_of_categoricalEquivalences hw

private def kanSpanResolution {A B C : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    (r : @CofibrantSpanResolution SSet.{u} _ joyalModelCategory A B C f g) :
    @CofibrantSpanResolution SSet.{u} _ kanQuillenModel A B C f g := by
  rcases r with ⟨apex, left, right, i, j, p, p₀, p₁, e₀, e₁, _, hCi, hCj, hw, hw₀, hw₁⟩
  have monoOfJoyalCofibration {X Y : SSet.{u}} (p : X ⟶ Y)
      (h : let := joyalModelCategory.{u}; Cofibration p) : Mono p := by
    let := joyalModelCategory.{u}
    have h' := (cofibration_iff _).1 h
    have hm : monomorphisms SSet.{u} p :=
      (congrArg (fun W : MorphismProperty SSet.{u} ↦ W p) joyalModelCategory_classes.{u}.1) ▸ h'
    exact hm
  let := kanQuillenModel.{u}
  have isCofibrantObj (X : SSet.{u}) : IsCofibrant X := by
    apply (isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial).2
    apply (cofibration_iff _).2
    rw [modelCategoryQuillen.cofibrations_eq]
    exact initialIsInitial.mono_from _
  have kanCofibration {X Y : SSet.{u}} (p : X ⟶ Y) (h : Mono p) : Cofibration p := by
    apply (cofibration_iff _).2
    rw [modelCategoryQuillen.cofibrations_eq]
    exact h
  exact {
    apex := apex
    left := left
    right := right
    i := i
    j := j
    π := p
    π₀ := p₀
    π₁ := p₁
    i_π₀ := e₀
    j_π₁ := e₁
    cofibrant_apex := isCofibrantObj apex
    cofibration_i := kanCofibration i (monoOfJoyalCofibration i hCi)
    cofibration_j := kanCofibration j (monoOfJoyalCofibration j hCj)
    weakEquivalence_π := (weakEquivalence_iff _).2
      (geometricWeakEquivalence_of_joyalWeakEquivalence p hw)
    weakEquivalence_π₀ := (weakEquivalence_iff _).2
      (geometricWeakEquivalence_of_joyalWeakEquivalence p₀ hw₀)
    weakEquivalence_π₁ := (weakEquivalence_iff _).2
      (geometricWeakEquivalence_of_joyalWeakEquivalence p₁ hw₁) }

/-- The original Kan--Quillen model's homotopy pushout condition. -/
def IsKanHomotopyPushout {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ D} {r : C ⟶ D}
    (sq : CommSq f g l r) : Prop := by
  let := kanQuillenModel.{u}
  exact IsHomotopyPushout sq

/-- A Joyal homotopy pushout is a Kan--Quillen homotopy pushout,
on exactly the same square and cofibrant span comparison. -/
theorem isKanHomotopyPushout_of_joyal {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {l : B ⟶ D} {r : C ⟶ D} {sq : CommSq f g l r}
    (h : let := joyalModelCategory.{u}; IsHomotopyPushout sq) : IsKanHomotopyPushout sq := by
  let r : @CofibrantSpanResolution SSet.{u} _ joyalModelCategory A B C f g := by
    let := joyalModelCategory.{u}
    exact CofibrantSpanResolution.ofSpan f g
  have hr : let := joyalModelCategory.{u}; WeakEquivalence (r.comparison sq) := by
    let := joyalModelCategory.{u}
    exact (isHomotopyPushout_iff sq r).1 h
  let := kanQuillenModel.{u}
  apply (isHomotopyPushout_iff sq (kanSpanResolution r)).2
  exact (weakEquivalence_iff _).2 (geometricWeakEquivalence_of_joyalWeakEquivalence _ hr)

end

end HigherToposTheory

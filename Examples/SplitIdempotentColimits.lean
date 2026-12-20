module

import HigherToposTheory.Chapter1.SplitIdempotentColimits
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Types.Basic

/-!
A two-stage diagram under `Unit` splits by collapsing the extra point at the first stage.
The second stage retains a point outside the image of the first stage, even after splitting.
The full colimit uses a separate splitting with point `Option Unit` under the same root.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory.SplitIdempotentColimits

namespace HigherToposTheory.Examples.SplitIdempotentColimits

private abbrev Rooted := Under (Unit : Type)

private def first : Rooted := Under.mk (↾fun _ ↦ false)
private def last : Rooted := Under.mk (↾fun _ ↦ (Sum.inl false : Bool ⊕ Bool))
private def splitFirst : Rooted := Under.mk (𝟙 _)

private def attach : first ⟶ last := Under.homMk (↾Sum.inl) rfl
private def splitAttach : splitFirst ⟶ first := Under.homMk (↾fun _ ↦ false) rfl

private def firstSplit : Retract splitFirst first where
  i := splitAttach
  r := Under.homMk (↾fun _ ↦ ()) rfl
  retract := rfl

private def lastSplit : Retract first last where
  i := Under.homMk (↾fun b : Bool ↦ if b then Sum.inr true else Sum.inl false) rfl
  r := Under.homMk (↾Sum.elim (fun _ ↦ false) id) rfl
  retract := by ext b; cases b <;> rfl

private abbrev original : Fin 2 ⥤ Rooted := ComposableArrows.mk₁ attach
private abbrev split : Fin 2 ⥤ Rooted := ComposableArrows.mk₁ splitAttach

private def stages : Retract split original where
  i := ComposableArrows.homMk₁ firstSplit.i lastSplit.i (by
    change splitAttach ≫ lastSplit.i = firstSplit.i ≫ attach
    exact Under.UnderMorphism.ext rfl)
  r := ComposableArrows.homMk₁ firstSplit.r lastSplit.r (by
    change attach ≫ lastSplit.r = firstSplit.r ≫ splitAttach
    exact Under.UnderMorphism.ext rfl)
  retract := ComposableArrows.hom_ext₁ firstSplit.retract lastSplit.retract

example : (stages.r ≫ stages.i) ≫ (stages.r ≫ stages.i) = stages.r ≫ stages.i ∧
    stages.r ≫ stages.i ≠ 𝟙 original := by
  refine ⟨by simp [Category.assoc], ?_⟩
  intro h
  have h₀ := NatTrans.congr_app h (0 : Fin 2)
  have htrue := ConcreteCategory.congr_hom (congrArg Under.Hom.right h₀) true
  exact Bool.noConfusion htrue

private def finalPoint : Rooted := Under.mk (↾fun _ ↦ (none : Option Unit))

private def finalSplit : Retract finalPoint last where
  i := Under.homMk (↾fun o ↦ if o.isSome then Sum.inr true else Sum.inl false) rfl
  r := Under.homMk (↾Sum.elim (fun _ ↦ none) (fun b ↦ if b then some () else none)) rfl
  retract := by ext o; cases o with | none => rfl | some u => cases u; rfl

private theorem finalSplit_eq : finalSplit.r ≫ finalSplit.i = lastSplit.r ≫ lastSplit.i := by
  ext x
  cases x with
  | inl b => rfl
  | inr b => cases b <;> rfl

private abbrev fullCocone := coconeOfDiagramTerminal (Fin.isTerminalLast 1) original
private abbrev fullColimit : IsColimit fullCocone :=
  colimitOfDiagramTerminal (Fin.isTerminalLast 1) original

private theorem fullSplit_eq : finalSplit.r ≫ finalSplit.i =
    colimitEndomorphism fullColimit (stages.r ≫ stages.i) := by
  rw [finalSplit_eq]
  apply fullColimit.hom_ext
  intro j
  rw [ι_colimitEndomorphism]
  exact (stages.r ≫ stages.i).naturality ((Fin.isTerminalLast 1).from j)

private def splitFullColimit := isColimit_splitCocone fullColimit stages finalSplit fullSplit_eq

-- The prescribed final point receives both the first-stage root and the surviving new point.
example : (splitCocone fullCocone stages finalSplit).ι.app (0 : Fin 2) =
    Under.homMk (↾fun _ : Unit ↦ (none : Option Unit)) rfl := rfl

example : ((splitCocone fullCocone stages finalSplit).ι.app (1 : Fin 2)).right true =
    some () := rfl

example : (splitFullColimit.desc (coconeOfDiagramTerminal (Fin.isTerminalLast 1) split)).right
    (some ()) = true := rfl

private abbrev Prefix := Set.Iio (1 : Fin 2)
private def zeroStage : Prefix := ⟨0, by decide⟩
private abbrev prefixInclusion : Prefix ⥤ Fin 2 :=
  (show Monotone ((↑) : Prefix → Fin 2) from fun _ _ h ↦ h).functor

private def prefixTerminal : IsTerminal zeroStage :=
  IsTerminal.ofUniqueHom (fun j ↦ homOfLE (by
    have h : j.val.val < 1 := j.property
    change j.val.val ≤ 0
    omega)) (fun _ _ ↦ Subsingleton.elim _ _)

private def vertex : Cocone prefixInclusion where
  pt := 1
  ι := { app := fun j ↦ homOfLE j.property.le }

private abbrev prefixColimit := colimitOfDiagramTerminal prefixTerminal (prefixInclusion ⋙ original)
private abbrev prefixStages :=
  stages.map ((Functor.whiskeringLeft Prefix (Fin 2) Rooted).obj prefixInclusion)

private theorem prefixSplit_eq : firstSplit.r ≫ firstSplit.i =
    colimitEndomorphism prefixColimit (prefixStages.r ≫ prefixStages.i) := by
  apply prefixColimit.hom_ext
  intro j
  exact ((prefixStages.r ≫ prefixStages.i).naturality (prefixTerminal.from j)).trans
    (ι_colimitEndomorphism prefixColimit _ j).symm

private abbrev originalCompare := prefixColimit.desc (original.mapCocone vertex)
private abbrev splitCompare := (isColimit_splitCocone prefixColimit prefixStages firstSplit
  prefixSplit_eq).desc (split.mapCocone vertex)

private def comparison := vertexComparisonRetract vertex stages prefixColimit firstSplit prefixSplit_eq

example : comparison.i.left = firstSplit.i ∧ comparison.i.right = lastSplit.i ∧
    comparison.r.left = firstSplit.r ∧ comparison.r.right = lastSplit.r :=
  ⟨rfl, rfl, rfl, rfl⟩

example : originalCompare = attach ∧ splitCompare = splitAttach := ⟨rfl, rfl⟩

example : ¬ IsIso originalCompare := by
  intro h
  have : IsIso ((Under.forget (Unit : Type)).map originalCompare) := inferInstance
  obtain ⟨b, hb⟩ := surjective_of_epi ((Under.forget (Unit : Type)).map originalCompare)
    (Sum.inr true)
  change Sum.inl b = Sum.inr true at hb
  cases hb

example : ¬ IsIso splitCompare := by
  intro h
  have : IsIso ((Under.forget (Unit : Type)).map splitCompare) := inferInstance
  obtain ⟨⟨⟩, htrue⟩ := surjective_of_epi ((Under.forget (Unit : Type)).map splitCompare) true
  exact Bool.noConfusion htrue

end HigherToposTheory.Examples.SplitIdempotentColimits

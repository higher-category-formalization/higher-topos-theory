module

import HigherToposTheory.Chapter6.FiberwiseLocalization

/-!
Narrow-import checks for HTT Lemmas 6.5.2.3 and 6.5.2.4. The hypotheses of both lemmas, stated
with the strict fiber `pullback p (SSet.const d)` and the predicate induced on it, elaborate from
this module alone, and the lemmas apply to them.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FiberwiseLocalizationImportTests

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- The closure hypothesis of HTT Lemmas 6.5.2.3 and 6.5.2.4. -/
abbrev ClosedUnderCartesian {C D : SSet.{u}} (p : C ⟶ D) (P : ObjectProperty C.HomotopyCategory) :
    Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge p e →
    P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 1))) →
      P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 0)))

/-- The full subcategory `(C₀)_d` of the strict fiber over `d`. -/
abbrev fiberProperty {C D : SSet.{u}} (p : C ⟶ D) (P : ObjectProperty C.HomotopyCategory)
    (d : D _⦋0⦌) :
    ObjectProperty (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory :=
  P.inverseImage (SSet.mapHomotopyCategory (pullback.fst p (SSet.const d)))

/-- Every vertex of `C` lying over `d` admits a `C₀`-localization when `(C₀)_d` is reflective. -/
example {C D : SSet.{u}} [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p)
    (P : ObjectProperty C.HomotopyCategory) (hP : ClosedUnderCartesian p P) (d : D _⦋0⦌)
    [(pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory]
    (hd : IsReflectiveSubcategory (fiberProperty p P d))
    (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ C, f.app (op ⦋0⦌) (iv 0) = (pullback.fst p _).app (op ⦋0⦌) z ∧
      IsLocalizationMorphism P f := by
  obtain ⟨f, hf₀, hf⟩ :=
    (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).1 hd z
  exact ⟨f ≫ pullback.fst p _, congrArg _ hf₀,
    hp.isLocalizationMorphism_of_strictFiber P hP d f hf⟩

example : List Lean.Name :=
  [``IsCartesianFibration.isLocalizationMorphism_of_strictFiber,
   ``IsCartesianFibration.isReflectiveSubcategory_of_strictFiber]

end FiberwiseLocalizationImportTests

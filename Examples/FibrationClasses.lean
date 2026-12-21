import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.UndercategoryLeftFibration

/-!
Witnesses for HTT Remark 2.0.0.5.

* The undercategory projection `C_{p/} ⟶ C` of a quasicategory is a left fibration (Corollary
  2.1.2.2), so by the diagram it is a coCartesian fibration, a categorical fibration and an inner
  fibration.
* The source point of the nerve of the walking isomorphism is an inner fibration that belongs to
  none of the other six classes. This follows from Remark 2.2.5.5 and the implications.
* `Δ¹ ⟶ Δ⁰` is a categorical fibration that is neither a left nor a right fibration, while both
  `Δ¹ ⟶ Δ⁰` and the identity of `Δ¹` are Cartesian and coCartesian fibrations.
* The vertex inclusions of `Δ¹` show that left and right fibrations are different classes, and so
  are Cartesian and coCartesian fibrations.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace FibrationClassesExamples

/-- The undercategory projection of a quasicategory lies in every class from left fibrations
downwards. -/
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    IsCocartesianFibration (simplicialUndercategoryProjection p) ∧
      SimplicialMap.IsCategoricalFibration (simplicialUndercategoryProjection p) ∧
      InnerFibration (simplicialUndercategoryProjection p) := by
  have h := (isLeftFibration_simplicialUndercategoryProjection p).isCocartesianFibration
  exact ⟨h, h.isCategoricalFibration,
    SimplicialMap.IsCategoricalFibration.innerFibration h.isCategoricalFibration⟩

/-- The source point of the walking isomorphism is an inner fibration in none of the other
classes: each of them is contained in the categorical fibrations. -/
example :
    InnerFibration coherentIso.sourceInclusion.{u} ∧
      ¬ SimplicialMap.IsCategoricalFibration coherentIso.sourceInclusion.{u} ∧
      ¬ IsCartesianFibration coherentIso.sourceInclusion.{u} ∧
      ¬ IsCocartesianFibration coherentIso.sourceInclusion.{u} ∧
      ¬ IsLeftFibration coherentIso.sourceInclusion.{u} ∧
      ¬ IsRightFibration coherentIso.sourceInclusion.{u} ∧
      ¬ Fibration coherentIso.sourceInclusion.{u} ∧
      ¬ trivialKanFibrations coherentIso.sourceInclusion.{u} := by
  obtain ⟨-, -, -, -, -, -, -, hInner, hNotCat⟩ := fibrationClasses_converses_fail.{u}
  obtain ⟨hTK, hKL, -, hLC, hRC', hCoCat, hCat, -⟩ :=
    fibrationClasses_implications coherentIso.sourceInclusion.{u}
  have hNotCart : ¬ IsCartesianFibration coherentIso.sourceInclusion.{u} := fun h ↦
    hNotCat (hCat h)
  have hNotCocart : ¬ IsCocartesianFibration coherentIso.sourceInclusion.{u} := fun h ↦
    hNotCat (hCoCat h)
  have hNotLeft : ¬ IsLeftFibration coherentIso.sourceInclusion.{u} := fun h ↦
    hNotCocart (hLC h)
  have hNotKan : ¬ Fibration coherentIso.sourceInclusion.{u} := fun h ↦ hNotLeft (hKL h)
  exact ⟨hInner, hNotCat, hNotCart, hNotCocart, hNotLeft,
    fun h ↦ hNotCart (hRC' h), hNotKan, fun h ↦ hNotKan (hTK h)⟩

/-- `Δ¹ ⟶ Δ⁰` is a categorical fibration but neither a left nor a right fibration. -/
example :
    SimplicialMap.IsCategoricalFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
      ¬ IsLeftFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
      ¬ IsRightFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  obtain ⟨-, -, -, ⟨-, hNotLeft⟩, ⟨hCart, hNotRight⟩, -⟩ := fibrationClasses_converses_fail.{u}
  exact ⟨hCart.isCategoricalFibration, hNotLeft, hNotRight⟩

/-- A trivial Kan fibration, here the identity of `Δ¹`, lies in every class of the diagram. -/
example :
    Fibration (𝟙 (Δ[1] : SSet.{u})) ∧ IsLeftFibration (𝟙 (Δ[1] : SSet.{u})) ∧
      IsRightFibration (𝟙 (Δ[1] : SSet.{u})) ∧ IsCocartesianFibration (𝟙 (Δ[1] : SSet.{u})) ∧
      IsCartesianFibration (𝟙 (Δ[1] : SSet.{u})) ∧
      SimplicialMap.IsCategoricalFibration (𝟙 (Δ[1] : SSet.{u})) ∧
      InnerFibration (𝟙 (Δ[1] : SSet.{u})) := by
  have hTriv : trivialKanFibrations (𝟙 (Δ[1] : SSet.{u})) :=
    MorphismProperty.id_mem _ _
  obtain ⟨hTK, hKL, hKR, hLC, hRC, -, hCat, hInner⟩ :=
    fibrationClasses_implications (𝟙 (Δ[1] : SSet.{u}))
  have hKan := hTK hTriv
  exact ⟨hKan, hKL hKan, hKR hKan, hLC (hKL hKan), hRC (hKR hKan), hCat (hRC (hKR hKan)),
    hInner (hCat (hRC (hKR hKan)))⟩

/-- The vertex inclusions of `Δ¹` separate left from right fibrations and Cartesian from
coCartesian fibrations. -/
example :
    (IsLeftFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
        ¬ IsRightFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ∧
      (IsCocartesianFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
        ¬ IsCartesianFibration (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  obtain ⟨-, ⟨hLeft, -⟩, -, -, -, -, ⟨-, hNotCart⟩, -⟩ := fibrationClasses_converses_fail.{u}
  exact ⟨⟨hLeft, fun h ↦ hNotCart h.isCartesianFibration⟩,
    ⟨hLeft.isCocartesianFibration, hNotCart⟩⟩

end FibrationClassesExamples

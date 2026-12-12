import HigherToposTheory

/-! Localized points detect different path components and identify the endpoints of a path. -/

open CategoryTheory HigherToposTheory MonoidalCategory
open scoped Topology unitInterval

universe u v w

namespace GeometricHomotopyPointsTests

private abbrev finiteCG (n : ℕ) : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Fin n), isWeakHausdorff_of_t2 _⟩

private abbrev segment : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of I, isWeakHausdorff_of_t2 _⟩

variable {D : Type v} [Category.{w} D] (L : CompactlyGeneratedWeakHausdorff.{0} ⥤ D)
  [L.IsLocalization cgWeakEquivalences]

example : L.map (cgPointMap (X := finiteCG 2) (0 : Fin 2)) ≠
    L.map (cgPointMap (X := finiteCG 2) (1 : Fin 2)) := by
  intro h
  obtain ⟨p⟩ := (localizedPoint_eq_iff (X := finiteCG 2) L _ _).1 h
  have e := p.continuous.isConst_of_preconnectedSpace 0 1
  rw [p.source, p.target] at e
  exact (by decide : (0 : Fin 2) ≠ 1) e

example : IsEmpty (L.obj cgPoint ⟶ L.obj (finiteCG 0)) := by
  constructor
  intro f
  obtain ⟨x, _⟩ := ZerothHomotopy.mk_surjective ((localizedPointEquiv L (finiteCG 0)).symm f)
  exact Fin.elim0 x

example : cgPointMap (X := segment) (0 : I) ≠ cgPointMap (X := segment) (1 : I) ∧
    L.map (cgPointMap (X := segment) (0 : I)) = L.map (cgPointMap (X := segment) (1 : I)) := by
  constructor
  · intro h
    exact zero_ne_one (α := I) (congrArg (fun k ↦ cgContinuousMap k PUnit.unit) h)
  · exact (localizedPoint_eq_iff (X := segment) L _ _).2
      ⟨⟨⟨id, continuous_id⟩, rfl, rfl⟩⟩

example {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y)
    (c : ZerothHomotopy X.obj) :
    geometricUnitHomEquiv Y (zerothHomotopyMap (cgContinuousMap f) c) =
      geometricUnitHomEquiv X c ≫ toGeometricHomotopyCategory.map f :=
  localizedPointEquiv_naturality _ f c

#print axioms HigherToposTheory.localizedPoint_eq_iff
#print axioms HigherToposTheory.localizedPointEquiv
#print axioms HigherToposTheory.localizedPointEquiv_naturality
#print axioms HigherToposTheory.geometricUnitHomEquiv_apply

end GeometricHomotopyPointsTests

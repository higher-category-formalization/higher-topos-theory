module

public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import LeanFormalizations.Quasicategories.SectionSpaceLimits
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter5.ContravariantColimitRestriction
public import HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter4.CofinalContravariantEquivalence
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# Section transport along a colimit cone

Restriction from the whole cone to its apex is an equivalence for right
fibration sections. The left evaluation of a chosen lift through the
actual cone cylinder therefore gives the same geometric colimit test.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CategoryTheory.BraidedCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual cone cylinder obtained by identifying the second fat join
factor with its single vertex. -/
def coneCylinderShape (K : SSet.{u}) : K ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (β_ _ _).hom ≫ (targetCylinderIso K).inv ≫ fatJoinCylinder K Δ[0] ≫ fatJoinComparison K Δ[0]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem coneCylinderShape_source (K : SSet.{u}) :
    SSet.ι₀ ≫ coneCylinderShape K = simplicialRightConeDiagram.app K := by
  rw [coneCylinderShape, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
    leftCylinderEndpoint_zero_inv_assoc, fatJoinInl_comparison]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem coneCylinderShape_target (K : SSet.{u}) :
    SSet.ι₁ ≫ coneCylinderShape K =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ simplicialRightConePoint.app K := by
  rw [coneCylinderShape, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
    leftCylinderEndpoint_one_inv_assoc]
  exact congrArg (SSet.stdSimplex.isTerminalObj₀.from K ≫ ·) (fatJoinInr_comparison K Δ[0])

set_option backward.isDefEq.respectTransparency false in
/-- For right fibration sections, any lift of the actual cone cylinder
over a colimit cone gives a geometric equivalence from the sections at
the apex to the sections on the original diagram. -/
theorem geometric_leftRestriction_of_colimitConeCylinder {K C : SSet.{u}}
    [C.Quasicategory] (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (y : C _⦋0⦌) :
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)
    let F := sectionSpaceFunctor p
    let A := Over.mk (simplicialRightConePoint.app K ≫ q)
    let B := Over.mk (coneCylinderShape K ≫ q)
    let T := Over.mk (SSet.stdSimplex.isTerminalObj₀.from K ≫ A.hom)
    let S := Over.mk (simplicialRightConeDiagram.app K ≫ q)
    ∀ (a : F.obj (Opposite.op A) ⟶ F.obj (Opposite.op B))
      (r : T ⟶ B) (t : T ⟶ A) (s : S ⟶ B)
      (_ : r.left = SSet.ι₁) (_ : s.left = SSet.ι₀),
      a ≫ F.map r.op = F.map t.op →
      simplicialGeometricWeakEquivalences (a ≫ F.map s.op) := by
  intro p F A B T S a r t s hr hs ha
  let apex : A ⟶ Over.mk q := Over.homMk (simplicialRightConePoint.app K) rfl
  let cyl : B ⟶ Over.mk q := Over.homMk (coneCylinderShape K) rfl
  let base : S ⟶ Over.mk q := Over.homMk (simplicialRightConeDiagram.app K) rfl
  have ht : t.left = SSet.stdSimplex.isTerminalObj₀.from K :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hSquare : r ≫ cyl = t ≫ apex := by
    apply Over.OverMorphism.ext
    change r.left ≫ coneCylinderShape K = t.left ≫ simplicialRightConePoint.app K
    rw [hr, ht]
    exact coneCylinderShape_target K
  have hBase : s ≫ cyl = base := by
    apply Over.OverMorphism.ext
    change s.left ≫ coneCylinderShape K = simplicialRightConeDiagram.app K
    rw [hs]
    exact coneCylinderShape_source K
  have hp : rightFibrations p := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  let : Mono apex.left := mono_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K)
  have hrAnodyne : IsRightAnodyne r.left := (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (hr.symm ▸ rightAnodyneExtensions_terminalCylinderEndpoint K)
  let : Mono r.left := mono_of_isRightAnodyne hrAnodyne
  have hA := geometric_sectionSpace_map_of_contravariant p hp apex
    (IsCofinal.contravariantHEquivalence
      (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K)))
  have hR := geometric_sectionSpace_map_of_contravariant p hp r
    (contravariantHEquivalences_of_isRightAnodyne r
      hrAnodyne)
  have hQ := simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((isColimitDiagram_iff_representableSectionRestriction q).1 hq y)
  have hBase' : F.map base.op = sectionSpaceRestriction (simplicialRightConeDiagram.app K) p q := by
    change sectionSpaceRestriction (simplicialRightConeDiagram.app K) p q ≫ eqToHom _ = _
    simp
  have hEqual : F.map cyl.op ≫ F.map r.op = (F.map apex.op ≫ a) ≫ F.map r.op := by
    rw [Category.assoc, ha, ← F.map_comp, ← op_comp, hSquare, op_comp, F.map_comp]
  let L := toKanHomotopyCategory.{u}
  have hIso := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hR
  let : IsIso (L.map (F.map r.op)) := hIso
  have he : L.map (F.map cyl.op) = L.map (F.map apex.op ≫ a) := by
    apply (cancel_mono (L.map (F.map r.op))).1
    rw [← L.map_comp, ← L.map_comp, hEqual]
  have hc : IsIso (L.map (F.map cyl.op ≫ F.map s.op)) := by
    rw [← F.map_comp, ← op_comp, hBase, hBase']
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hQ
  have hA' := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ hA
  let : IsIso (L.map (F.map apex.op)) := hA'
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  change IsIso (L.map (a ≫ F.map s.op))
  have hcomp : IsIso (L.map (F.map apex.op) ≫ L.map (a ≫ F.map s.op)) := by
    rw [← L.map_comp, ← Category.assoc, L.map_comp, ← he, ← L.map_comp]
    exact hc
  exact IsIso.of_isIso_comp_left (L.map (F.map apex.op)) (L.map (a ≫ F.map s.op))

end
end HigherToposTheory

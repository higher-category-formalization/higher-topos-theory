module

public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeOne
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeOne
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
# Transport on every strict degree-one boundary point
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

private def unpackFunctionSpacePoint {K X : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj X) : K ⟶ X :=
  (functionSpaceVertexEquiv K X).symm (SSet.yonedaEquiv a)

private theorem functionSpaceDiagramPoint_unpack {K X : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj X) :
    functionSpaceDiagramPoint (unpackFunctionSpacePoint a) = a := by
  simp only [functionSpaceDiagramPoint, unpackFunctionSpacePoint, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

private theorem functionSpaceDiagramPoint_injective {K X : SSet.{u}} :
    Function.Injective (functionSpaceDiagramPoint (B := K) (Y := X)) :=
  SSet.yonedaEquiv.symm.injective.comp (functionSpaceVertexEquiv K X).injective

set_option backward.isDefEq.respectTransparency false in
/-- A point of the strict source supplies both hemisphere data and the exact
constant base vertex, with no choice of representative up to homotopy. -/
theorem degreeOneSourcePoint_surjective {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (x : (Δ[0] : SSet.{u}) ⟶ liftedSphere p q 0) :
    ∃ (a : Lower 0 ⟶ X) (b : Sphere 0 ⟶ Y) (z : Z _⦋0⦌)
      (ha : a ≫ p = lowerSphere 0 ≫ b) (hb : b ≫ q = SSet.const z),
      x = degreeOneSourcePoint p q a b z ha hb := by
  let a := unpackFunctionSpacePoint (x ≫ pullback.fst _ _)
  let b := unpackFunctionSpacePoint (x ≫ pullback.snd _ _ ≫ pullback.fst _ _)
  let t := unpackFunctionSpacePoint (x ≫ pullback.snd _ _ ≫ pullback.snd _ _)
  let z := SSet.yonedaEquiv t
  have hz : t = SSet.const z := (SSet.yonedaEquiv.symm_apply_apply t).symm.trans
    (SSet.yonedaEquiv_symm_zero z)
  have ha : a ≫ p = lowerSphere 0 ≫ b := by
    apply functionSpaceDiagramPoint_injective
    rw [← functionSpaceDiagramPoint_postcompose, ← functionSpaceDiagramPoint_pre]
    simp only [a, b, functionSpaceDiagramPoint_unpack, Category.assoc, pullback.condition]
  have hb : b ≫ q = SSet.const z := by
    apply functionSpaceDiagramPoint_injective
    have hconst : stdSimplex.isTerminalObj₀.from (Sphere 0) ≫ t = SSet.const z := by
      rw [hz, SSet.comp_const]
    rw [← functionSpaceDiagramPoint_postcompose, ← hconst, ← functionSpaceDiagramPoint_pre]
    simp only [b, t, functionSpaceDiagramPoint_unpack, Category.assoc, pullback.condition, constantFamily]
  refine ⟨a, b, z, ha, hb, ?_⟩
  apply pullback.hom_ext
  · simp only [degreeOneSourcePoint, pullback.lift_fst, a, functionSpaceDiagramPoint_unpack]
  · rw [degreeOneSourcePoint, pullback.lift_snd]
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, b, functionSpaceDiagramPoint_unpack, Category.assoc]
    · simp only [pullback.lift_snd, ← hz, t, functionSpaceDiagramPoint_unpack, Category.assoc]

/-- The oriented loop is natural under maps of the three edges. -/
theorem hemisphereLoop_map {D Y : SSet.{u}} [D.KanComplex] [Y.KanComplex]
    (k : D ⟶ Y) {a b c : D _⦋0⦌} (e₀ : Edge a b) (e₁ : Edge a c) (e₂ : Edge b c) :
    (mapHomotopyCategory k).map (hemisphereLoop e₀ e₁ e₂).asIso.hom =
      (hemisphereLoop (e₀.map k) (e₁.map k) (e₂.map k)).asIso.hom := by
  let : IsIso (HomotopyCategory.homMk e₁) := isIso_lower_edge e₁
  simp only [hemisphereLoop, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Functor.map_comp, Functor.map_inv, mapHomotopyCategory_map_homMk]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The three oriented edges of a sphere over a constant point can all
be taken in the strict fiber over that point. Their projections are the
literal hemisphere edges used to compute transport. -/
theorem exists_degreeOneFiberLoop {Y Z : SSet.{u}} (q : Y ⟶ Z)
    (b : Sphere.{u} 0 ⟶ Y) (z : Z _⦋0⦌) (hb : b ≫ q = SSet.const z) :
    let z₀ : (Δ[0] : SSet.{u}) ⟶ Z := SSet.const z
    let π := pullback.fst q z₀
    ∃ (v₀ v₁ v₂ : (pullback q z₀) _⦋0⦌)
      (e₀ : Edge v₀ v₁) (e₁ : Edge v₀ v₂) (e₂ : Edge v₁ v₂),
      SSet.yonedaEquiv.symm (e₀.map π).edge =
        degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorFirst ∧
      SSet.yonedaEquiv.symm (e₁.map π).edge =
        degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorLast ∧
      SSet.yonedaEquiv.symm (e₂.map π).edge = upperSphere 0 ≫ b := by
  intro z₀ π
  let l : Sphere.{u} 0 ⟶ pullback q z₀ :=
    pullback.lift b (stdSimplex.isTerminalObj₀.from _) (hb.trans (SSet.comp_const _ z).symm)
  have hl : l ≫ π = b := pullback.lift_fst _ _ _
  obtain ⟨v₀, v₁, v₂, e₀, e₁, e₂, h₀, h₁, h₂⟩ := exists_degreeOneLoopEdges l
  refine ⟨v₀, v₁, v₂, e₀, e₁, e₂, ?_, ?_, ?_⟩
  all_goals simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, h₀, h₁, h₂,
    degreeOneLowerLift, Category.assoc, hl]

/-- The contraction of the actual restricted point and its two fiber
components are related by the oriented loop of its sphere. -/
structure DegreeOneRestrictionTransport {X Y Z : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (q : Y ⟶ Z) (hp : leftFibrations p)
    (x : (Δ[0] : SSet.{u}) ⟶ liftedSphere p q 0) where
  lower : Lower 0 ⟶ X
  sphere : Sphere 0 ⟶ Y
  base : Z _⦋0⦌
  lower_over : lower ≫ p = lowerSphere 0 ≫ sphere
  sphere_over : sphere ≫ q = SSet.const base
  source_eq : x = degreeOneSourcePoint p q lower sphere base lower_over sphere_over
  a : Y _⦋0⦌
  b : Y _⦋0⦌
  c : Y _⦋0⦌
  lowerFirst : Edge a b
  lowerLast : Edge a c
  upper : Edge b c
  lowerFirst_eq : SSet.yonedaEquiv.symm lowerFirst.edge =
    degreeOneLowerLift (lowerSphere 0 ≫ sphere) degreeZeroEquatorFirst
  lowerLast_eq : SSet.yonedaEquiv.symm lowerLast.edge =
    degreeOneLowerLift (lowerSphere 0 ≫ sphere) degreeZeroEquatorLast
  upper_eq : SSet.yonedaEquiv.symm upper.edge = upperSphere 0 ≫ sphere
  fixed : (pullback p (SSet.yonedaEquiv.symm c)) _⦋0⦌
  moved : (pullback p (SSet.yonedaEquiv.symm c)) _⦋0⦌
  fixed_eq : (pullback.fst p (SSet.yonedaEquiv.symm c)).app (op ⦋0⦌) fixed =
    SSet.yonedaEquiv (degreeZeroEquatorLast ≫ equatorLower 0 ≫ lower)
  contraction : (Δ[1] : SSet.{u}) ⟶ liftedEquator p 0
  contraction_source : stdSimplex.δ (1 : Fin 2) ≫ contraction = x ≫ restriction p q 0
  contraction_evaluation : contraction ≫ degreeZeroLastEvaluation p =
    stdSimplex.isTerminalObj₀.from _ ≫
      functionSpaceDiagramPoint (degreeZeroEquatorLast ≫ equatorLower 0 ≫ lower)
  contraction_upper : (stdSimplex.δ (0 : Fin 2) ≫ contraction) ≫ pullback.snd _ _ =
    functionSpaceDiagramPoint (stdSimplex.isTerminalObj₀.from _ ≫
      degreeZeroLastVertexMap (upperSphere 0 ≫ sphere))
  contraction_target : (stdSimplex.δ (0 : Fin 2) ≫ contraction) ≫ pullback.fst _ _ ≫
    pointEvaluation degreeZeroEquatorFirst X =
      functionSpaceDiagramPoint (SSet.yonedaEquiv.symm
        ((pullback.fst p (SSet.yonedaEquiv.symm c)).app (op ⦋0⦌) moved))
  fiberLoop :
    let z₀ : (Δ[0] : SSet.{u}) ⟶ Z := SSet.const base
    let π := pullback.fst q z₀
    ∃ (v₀ v₁ v₂ : (pullback q z₀) _⦋0⦌)
      (e₀ : Edge v₀ v₁) (e₁ : Edge v₀ v₂) (e₂ : Edge v₁ v₂),
      (e₀.map π).edge = lowerFirst.edge ∧ (e₁.map π).edge = lowerLast.edge ∧
        (e₂.map π).edge = upper.edge
  transport : (fiberComponentAction p hp c).smul (hemisphereLoop lowerFirst lowerLast upper)
    (π₀.mk fixed) = π₀.mk moved

/-- Every strict degree-one source point admits the comparison with loop
transport at its last vertex. The upper lift is supplied by left fibrancy. -/
theorem exists_degreeOneRestrictionTransport {X Y Z : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (q : Y ⟶ Z) (hp : leftFibrations p)
    (x : (Δ[0] : SSet.{u}) ⟶ liftedSphere p q 0) :
    Nonempty (DegreeOneRestrictionTransport p q hp x) := by
  obtain ⟨a, b, z, ha, hb, hx⟩ := degreeOneSourcePoint_surjective p q x
  obtain ⟨t, ht, ht₀⟩ := exists_degreeOneUpperLift p hp a b ha
  let z₀ : (Δ[0] : SSet.{u}) ⟶ Z := SSet.const z
  let π := pullback.fst q z₀
  obtain ⟨v₀, v₁, v₂, e₀, e₁, e₂, h₀, h₁, h₂⟩ := exists_degreeOneFiberLoop q b z hb
  obtain ⟨fixed, moved, hfixed, hmoved, htransport⟩ :=
    degreeOneRestriction_action p hp a b ha t ht ht₀ (e₀.map π) (e₁.map π) (e₂.map π) h₀ h₁ h₂
  obtain ⟨H, hsource, hlast, hupper, htarget⟩ :=
    exists_degreeOneRestrictionContraction p q a b z ha hb t ht ht₀
  refine ⟨⟨a, b, z, ha, hb, hx, _, _, _, e₀.map π, e₁.map π, e₂.map π, h₀, h₁, h₂, fixed, moved,
    hfixed, H, hsource.trans (congrArg (· ≫ restriction p q 0) hx.symm), hlast, hupper, ?_,
    ⟨v₀, v₁, v₂, e₀, e₁, e₂, rfl, rfl, rfl⟩, htransport⟩⟩
  rwa [hmoved, Equiv.symm_apply_apply]


end

end HigherToposTheory.RelativeHomotopyBoundary

module

import HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter3.BicartesianDualClassification

/-!
# The shifted section of HTT 6.3.5.13 (b″), pp. 625–626

The interval is written first to match the cylinder lifting theorem. The terminal
shift and the orientation of its base-change squares follow Keima Akasaka
(@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

noncomputable section

open PointwiseKanExtension BicartesianDualClassification

private abbrev Base := (simplexCategoryNerve.{v}).op

private def shift : Base.{v} ⟶ Base.{v} :=
  AugmentedSimplicialObjectIn.forget (SimplicialObjectIn.terminalShift (𝟙 Base.{v}))

private def β₀ : (Δ[1] : SSet.{v}) ⊗ Base.{v} ⟶ Base.{v} :=
  uncurry (SimplicialObjectIn.terminalShiftTransformation (𝟙 Base.{v}))

private theorem source : leftCylinderEndpoint 0 Base.{v} ≫ β₀ = shift := by
  rw [β₀, ← curry_arrowEndpoint, curry_uncurry]
  exact SimplicialObjectIn.terminalShiftTransformation_source (𝟙 Base)

private theorem target : leftCylinderEndpoint 1 Base.{v} ≫ β₀ = 𝟙 Base := by
  rw [β₀, ← curry_arrowEndpoint, curry_uncurry]
  exact SimplicialObjectIn.terminalShiftTransformation_target (𝟙 Base)

set_option backward.isDefEq.respectTransparency false in
private theorem overDiagram {C : SSet.{v}} (F : SimplicialObjectIn C) :
    curry (β₀ ≫ F) = F.terminalShiftTransformation := by
  rw [β₀, curry_natural_right, curry_uncurry]
  simp only [SimplicialObjectIn.terminalShiftTransformation,
    Category.assoc, ← curry_natural_right]
  rfl

variable {Z : SSet.{v}} (q : Z ⟶ Base.{v})

private abbrev sectionMap (s : (cartesianSections q : SSet.{v}) _⦋0⦌) :=
  (strictSectionVertexEquiv q (𝟙 Base) s.val).val

private def Vertical (β : (Δ[1] : SSet.{v}) ⊗ Base ⟶ Z) : Prop :=
  ∀ x : Base.{v} _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ β)

/-- The lift exists before imposing base change. It works for every Cartesian
section, in particular the chosen final one. -/
private theorem existsLift (hq : IsCocartesianFibration q)
    (s : (cartesianSections q : SSet.{v}) _⦋0⦌) :
    ∃ β : (Δ[1] : SSet.{v}) ⊗ Base ⟶ Z,
      leftCylinderEndpoint 0 Base ≫ β = shift ≫ sectionMap q s ∧
      β ≫ q = β₀ ∧ Vertical q β := by
  obtain ⟨β, hs, hp, hv⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder hq
    (shift ≫ sectionMap q s) β₀ (by
      rw [Category.assoc, sectionMap, (strictSectionVertexEquiv q (𝟙 Base) s.val).property,
        Category.comp_id, ← source, leftCylinderEndpoint, stdSimplex.δ_one_eq_const,
        SSet.comp_const])
  refine ⟨β, ?_, hp, hv⟩
  unfold leftCylinderEndpoint
  rwa [stdSimplex.δ_one_eq_const, SSet.comp_const] at hs

/-- Beck–Chevalley in edge form for one specified square. With time first,
the top row is Cartesian and the two vertical arrows are coCartesian.
The conclusion says the bottom row exhibits Cartesian transport, i.e. the
comparison from bₙ! (Tα)* to α* bₘ! is invertible. -/
private def BaseChange (e : (Δ[1] : SSet.{v}) ⟶ Base) : Prop :=
  ∀ L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Z,
    L ≫ q = Δ[1] ◁ e ≫ β₀ →
    IsCartesianEdge q (leftCylinderEndpoint 0 Δ[1] ≫ L) →
    (∀ x : (Δ[1] : SSet.{v}) _⦋0⦌,
      IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ L)) →
    IsCartesianEdge q (leftCylinderEndpoint 1 Δ[1] ≫ L)

private theorem existsCartesianLift (hq : IsBicartesianFibration q)
    (s : (cartesianSections q : SSet.{v}) _⦋0⦌)
    (hBC : ∀ e, BaseChange q e) :
    ∃ (β : (Δ[1] : SSet.{v}) ⊗ Base ⟶ Z) (U : (cartesianSections q : SSet.{v}) _⦋0⦌),
      leftCylinderEndpoint 0 Base ≫ β = shift ≫ sectionMap q s ∧
      β ≫ q = β₀ ∧ Vertical q β ∧ leftCylinderEndpoint 1 Base ≫ β = sectionMap q U := by
  obtain ⟨β, h₀, hp, hv⟩ := existsLift q hq.2 s
  let t := leftCylinderEndpoint 1 Base ≫ β
  have ht : t ≫ q = 𝟙 Base := by unfold t; rw [Category.assoc, hp, target]
  have hc : ∀ e : (Δ[1] : SSet.{v}) ⟶ Base, IsCartesianEdge q (e ≫ t) := by
    intro e
    have row (i : Fin 2) :
        leftCylinderEndpoint i Δ[1] ≫ (Δ[1] ◁ e) ≫ β = e ≫ leftCylinderEndpoint i Base ≫ β := by
      rw [← Category.assoc, ← Category.assoc e]
      congr 1
    unfold t
    rw [← row 1]
    refine hBC e _ (by rw [Category.assoc, hp]) ?_ ?_
    · rw [row, h₀, ← Category.assoc]
      exact (mem_cartesianSections_vertex q s.val).1 s.property (e ≫ shift)
    · intro x
      rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp]
      exact hv _
  let a := (strictSectionVertexEquiv q (𝟙 Base)).symm ⟨t, ht⟩
  have ha : (strictSectionVertexEquiv q (𝟙 Base) a).val = t :=
    congrArg Subtype.val ((strictSectionVertexEquiv q (𝟙 Base)).apply_symm_apply ⟨t, ht⟩)
  have hm : a ∈ (cartesianSections q).obj (op ⦋0⦌) := by
    rw [mem_cartesianSections_vertex, ha]
    exact hc
  exact ⟨β, ⟨a, hm⟩, h₀, hp, hv, ha.symm⟩

/-- For the classifying fibration, the remaining geometric input is base
change along each actual pullback of the terminal shift. The groupoid
condition supplies those pullbacks. The same β projects to the transformation
whose source has the prescribed augmented realization. -/
private theorem groupoidShift
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {E : SSet.{u + 2}} (p : E ⟶ Base) (hp : IsBicartesianFibration p)
    (one : {s : (cartesianSections p : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections p : SSet.{u + 2}) s})
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange p e) :
    let F := X ≫ rTopEt.{u}.ι
    let A := SimplicialObjectIn.terminalShift F
    IsGeometricRealization (shift ≫ F) A ∧
      A.augmentationVertex = SimplicialObjectIn.degree F 0 ∧
      Subcomplex.range A ≤ rTopEt.{u} ∧
      ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ E)
        (U : (cartesianSections p : SSet.{u + 2}) _⦋0⦌),
        leftCylinderEndpoint 0 Base ≫ β = shift ≫ sectionMap p one.val ∧
        β ≫ p = β₀ ∧ Vertical p β ∧ leftCylinderEndpoint 1 Base ≫ β = sectionMap p U ∧
        curry ((β ≫ p) ≫ F) = SimplicialObjectIn.terminalShiftTransformation F := by
  intro F A
  obtain ⟨hr, ha, he⟩ := terminalShift_rTopEt_realizes X
  have hcart := (isCartesianTransformation_terminalShift_rTopEt hX).1
  obtain ⟨β, U, h₀, hb, hv, h₁⟩ := existsCartesianLift p hp one.val (fun e ↦
    hBC e (by rw [overDiagram]; exact hcart e))
  refine ⟨?_, ha, he, β, U, h₀, hb, hv, h₁, by rw [hb, overDiagram]⟩
  have heq : shift ≫ F = A.forget := by
    rw [← source, Category.assoc, ← curry_arrowEndpoint, overDiagram]
    exact SimplicialObjectIn.terminalShiftTransformation_source F
  rw [heq]
  exact hr

end

end HigherToposTheory.ShiftSection

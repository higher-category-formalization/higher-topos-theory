module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.EtaleSliceFibration

/-!
HTT Theorem 6.3.5.13 (b″), p. 625. Evaluate the final Cartesian section
in the strict fibres of the realization cone. The shift in the client follows
Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification

private theorem pointFinal {Z : SSet.{u}} (q : Z ⟶ Base)
    (heval : ∀ s : Base.{u} _⦋0⦌, IsLeftExact (cartesianSectionsEvaluation q s))
    (one : {s : (cartesianSections q : SSet.{u}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u}) s}) :
    ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val := by
  intro j
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective j
  rw [SSet.yonedaEquiv_symm_zero]
  refine ⟨_, (heval s).isFinal_image one.property, ?_⟩
  rw [← SSet.const_comp, cartesianSectionsEvaluation, Category.assoc,
    Category.assoc (cartesianSections q).ι, ← Category.assoc,
    comp_strictFiberSectionEvaluation_fst, SSet.const_comp]
  change _ = SSet.const s ≫ pointProdSection Base ≫
    (sectionSpaceHomEquiv q (𝟙 Base) Δ[0] (SSet.yonedaEquiv.symm one.val.val)).val
  rw [SSet.yonedaEquiv_symm_zero, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointProdSection]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

open EtaleSliceFibration

/-- Apply the shift on the realization model whose evaluations are inverse images. -/
private theorem shiftedSliceOfGeometricEvaluation
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (heval : ∀ s : Base.{u + 2} _⦋0⦌,
      IsLeftGeometricMorphism.{u, u + 2} (cartesianSectionsEvaluation q s))
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange q e) :
    ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌),
      Vertical q β ∧
      IsCocartesianFibration (ShiftSlice.proj q baseCylinder (lifted q β h)) ∧
      (∀ i : Δ[0] ⟶ Base, categoricalEquivalences
        (ShiftSlice.zeroForgetAt q baseCylinder (lifted q β h) shift zeroBase i)) ∧
      SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U := by
  refine shiftedSlice X hX q hq one (pointFinal q ?_ one) hBC
  intro s
  obtain ⟨φ, hφ⟩ := heval s
  rw [← hφ]
  exact φ.leftExact

end HigherToposTheory.ShiftSection

module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def baseCylinder : Base.{u} ⊗ Δ[1] ⟶ Base.{u} :=
  (β_ Base Δ[1]).hom ≫ β₀

private theorem zeroBase : SSet.ι₀ ≫ baseCylinder.{u} = shift := by
  rw [baseCylinder, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, source]

variable {E : SSet.{u}} (p : E ⟶ Base)
  (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ E) (hb : β ≫ p = β₀)

private def lifted (h : β ≫ p = β₀) :
    Over.mk (𝟙 (Base ⊗ Δ[1])) ⟶ Over.mk (pullback.snd p baseCylinder) :=
  Over.homMk (pullback.lift ((β_ Base Δ[1]).hom ≫ β) (𝟙 _)
    (by rw [Category.assoc, h, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _)

private theorem lifted_fst (h : β ≫ p = β₀) :
    (lifted p β h).left ≫ pullback.fst p baseCylinder = (β_ Base Δ[1]).hom ≫ β :=
  pullback.lift_fst _ _ _

private theorem zeroAt (hp : IsCocartesianFibration p)
    (h : β ≫ p = β₀)
    (one : (cartesianSections p : SSet.{u}) _⦋0⦌)
    (h₀ : leftCylinderEndpoint 0 Base ≫ β = shift ≫ sectionMap p one)
    (i : Δ[0] ⟶ Base)
    (y : (pullback p (i ≫ shift)) _⦋0⦌)
    (hy : IsFinal _ y)
    (hpoint : (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst p (i ≫ shift) =
      i ≫ shift ≫ sectionMap p one) :
    categoricalEquivalences
      (ShiftSlice.zeroForgetAt p baseCylinder (lifted p β h) shift zeroBase i) := by
  apply ShiftSlice.zeroForgetAt_equivalence _ _ _ _ _ hp i y hy
  rw [lifted_fst, ← Category.assoc SSet.ι₀, ι₀_braiding_eq_leftCylinderEndpoint, h₀, hpoint]

private theorem shiftedSlice
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (hpoint : ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val)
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
  obtain ⟨_, _, _, β, U, h₀, h, hv, h₁, _⟩ := groupoidShift X hX q hq one hBC
  refine ⟨β, h, U, hv, ShiftSlice.cocartesian _ _ _ hq.2, ?_, ?_⟩
  · intro i
    obtain ⟨y, hy, hval⟩ := hpoint (i ≫ shift)
    rw [Category.assoc] at hval
    exact zeroAt q β hq.2 h one.val h₀ i y hy hval
  · rw [lifted_fst, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, h₁]

end
end HigherToposTheory.ShiftSection

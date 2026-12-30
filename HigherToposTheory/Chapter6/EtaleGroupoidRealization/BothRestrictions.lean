module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CoCartRestriction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CartRestriction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FiberEq

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalFamily
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionMap
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionSlice
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter6.ToposFibrations

/-!
# CoCartesian transport on the sections of the zero face

HTT Theorem 6.3.5.13 (b″), pp. 625–626. Evaluate the vertical family of
the relative slice before forgetting to the ambient functor category.
The terminal shift convention follows Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open ShiftSlice PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

set_option backward.isDefEq.respectTransparency false

private theorem actualRestrictionComparison
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base)
    (hq : IsBicartesianFibration q) (hclass : IsCartesianClassifiedBy q (label X))
    (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β)
    (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (hp : IsCocartesianFibration (sliceMap q β h))
    (hf : categoricalEquivalences (zeroForget q baseCylinder (lifted q β h) shift zeroBase)) :
    let s := lifted q β h
    let p := sliceMap q β h
    let A := zeroFace q baseCylinder s
    let a := zeroProjection q baseCylinder s
    let b := oneProjection q baseCylinder s
    let r := pullback.snd q shift
    let C := (cartesianSections a : SSet.{u + 2})
    let forget₁ := cartesianSectionsOneForget q hq.1 β h U hU
    let cmp := cartesianSectionOneFaceComparison q hq.1 β h U hU
    ∃ (L : A ⊗ Δ[1] ⟶ total q baseCylinder s) (F : A ⟶ oneFace q baseCylinder s)
      (H : C ⊗ Δ[1] ⟶ (ihom Base).obj Z),
      SSet.ι₀ ≫ L = pullback.fst p SSet.ι₀ ∧
      L ≫ p = a ▷ Δ[1] ∧
      (∀ x : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ L)) ∧
      F ≫ pullback.fst p SSet.ι₁ = SSet.ι₁ ≫ L ∧
      F ≫ b = a ∧
      H ≫ (ihom Base).map q = snd C Δ[1] ≫ curry baseCylinder ∧
      (∀ t : C _⦋0⦌, IsCocartesianEdge ((ihom Base).map q)
        (lift (SSet.const t) (𝟙 Δ[1]) ≫ H)) ∧
      categoricalEquivalences F ∧
        ∃ (E₀ : C ⟶ (cartesianSections r : SSet.{u + 2}))
          (E₁ : C ⟶ (cartesianSections b : SSet.{u + 2})),
          categoricalEquivalences E₀ ∧ categoricalEquivalences E₁ ∧
          SSet.ι₀ ≫ H = E₀ ≫ sectionInclusion r ≫ (ihom Base).map (pullback.fst q shift) ∧
          SSet.ι₁ ≫ H = E₁ ≫ forget₁ ≫ sectionInclusion q ∧
          categoricalEquivalences cmp ∧
          cmp ≫ forget₁ = simplicialOvercategoryProjection (SSet.const U) := by
  intro s p A a b r C forget₁ cmp
  obtain ⟨L, F, H, h₀, hL, hV, hF₁, hF₂, over, co, compare⟩ :=
    cocartesianRestrictionComparison q hq β h U hU hp hf
  have he := endpointEquivalence X q hq hclass β h hv h₀ hL hV hF₁ hF₂
  exact ⟨L, F, H, h₀, hL, hV, hF₁, hF₂, over, co, he, compare he⟩

end HigherToposTheory.ShiftSection

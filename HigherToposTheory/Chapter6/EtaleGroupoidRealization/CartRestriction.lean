module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.ToposFibrations

/-!
# Cartesian restriction along the terminal shift

HTT Theorem 6.3.5.13 (b″), pp. 625–626. The shift convention follows
Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
The base edge is the transpose of `baseCylinder`, i.e. β₀ with time last.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension

variable {Z : SSet.{v}} (q : Z ⟶ Base.{v})

/-- Each component is the value of the Cartesian section on the corresponding
edge of β₀. -/
private theorem cartesianShiftEdge (hq : IsCartesianFibration q)
    (s : (cartesianSections q : SSet.{v}) _⦋0⦌) :
    IsCartesianEdge ((ihom Base).map q) (curry (baseCylinder ≫ sectionMap q s)) := by
  apply (isCartesianEdge_ihom_map_iff hq Base _).2
  intro j
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  exact (mem_cartesianSections_vertex q s.val).1 s.property _

/-- The right transport over β₀, with both endpoints in the ambient functor
category. At zero we forget the pullback coordinate of the restricted section.
At one we have the original inclusion. -/
private theorem cartesianShiftRestriction (hq : IsCartesianFibration q) :
    let C := (cartesianSections q : SSet.{v})
    let p := pullback.snd q shift
    ∃ H : C ⊗ Δ[1] ⟶ (ihom Base).obj Z,
      H ≫ (ihom Base).map q = snd C Δ[1] ≫ curry baseCylinder ∧
      SSet.ι₀ ≫ H = cartesianSectionsRestriction q hq shift ≫ (cartesianSections p).ι ≫
        pullback.fst ((ihom Base).map p) (functionSpaceDiagramPoint (𝟙 Base)) ≫
        (ihom Base).map (pullback.fst q shift) ∧
      SSet.ι₁ ≫ H = (cartesianSections q).ι ≫
        pullback.fst ((ihom Base).map q) (functionSpaceDiagramPoint (𝟙 Base)) ∧
      ∀ s : C _⦋0⦌, lift (SSet.const s) (𝟙 Δ[1]) ≫ H =
          curry (baseCylinder ≫ sectionMap q s) ∧
        IsCartesianEdge ((ihom Base).map q) (lift (SSet.const s) (𝟙 Δ[1]) ≫ H) := by
  intro C p
  let F := (sectionSpaceHomEquiv q (𝟙 Base) C (cartesianSections q).ι).val
  let w : Base ⊗ (C ⊗ Δ[1]) ⟶ Base ⊗ C :=
    lift (Base ◁ snd C Δ[1] ≫ baseCylinder) (snd _ _ ≫ fst C Δ[1])
  refine ⟨curry (w ≫ F), ?_, ?_, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      Category.assoc, show F ≫ q = fst Base C ≫ 𝟙 Base from
        (sectionSpaceHomEquiv q (𝟙 Base) C (cartesianSections q).ι).property,
      Category.comp_id, lift_fst]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, uncurry_natural_right]
    refine Eq.trans ?_ (cartesianSectionsRestriction_ι_family q hq shift).symm
    have hw : Base ◁ (SSet.ι₀ : C ⟶ _) ≫ w = shift ▷ C := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc,
          show Base ◁ (SSet.ι₀ : C ⟶ _) ≫ Base ◁ snd C Δ[1] =
            fst Base C ≫ SSet.ι₀ by rfl, Category.assoc, zeroBase, whiskerRight_fst]
      · rfl
    rw [hw]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have hw : Base ◁ (SSet.ι₁ : C ⟶ _) ≫ w = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc,
          show Base ◁ (SSet.ι₁ : C ⟶ _) ≫ Base ◁ snd C Δ[1] =
            fst Base C ≫ SSet.ι₁ by rfl, Category.assoc, baseCylinder,
          ← Category.assoc SSet.ι₁, ι₁_braiding_eq_leftCylinderEndpoint, target,
          Category.comp_id, Category.id_comp]
      · rfl
    rw [hw, Category.id_comp]
    rfl
  · intro s
    have he : lift (SSet.const s) (𝟙 Δ[1]) ≫ curry (w ≫ F) =
        curry (baseCylinder ≫ sectionMap q s) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
      have hs : sectionMap q s =
          lift (SSet.const s) (𝟙 Base) ≫ sectionSpaceParameterFamily q (𝟙 Base)
            (cartesianSections q).ι :=
        strictSectionVertexEquiv_parameter q (𝟙 Base) (cartesianSections q).ι s
      rw [hs, sectionSpaceParameterFamily_eq, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      rfl
    exact ⟨he, he.symm ▸ cartesianShiftEdge q hq s⟩

end HigherToposTheory.ShiftSection

module

import HigherToposTheory.Chapter4.OrdinaryNerveCones
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Limits in the nerve of `AsSmall Type`

Witnesses for `HigherToposTheory.Chapter4.OrdinaryNerveCones` in the nerve of the small category
`AsSmall Type`, whose hom-sets are not subsingletons, so that the legs of a cone matter.

1. The cartesian product `X × Y` with its projections is a Book product diagram in the nerve.
2. The fan `Bool ← Bool → Bool` given by two identities is not: the projections of
   `Bool × Bool` would have to agree.
3. The set-theoretic pullback of two maps is a Book limit diagram over the cospan shape.
4. `PUnit` is a product of the empty family in the nerve.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

namespace OrdinaryNerveConesExamples

noncomputable section

/-- Types of the lowest universe, as a small category in `Type 1`. -/
private abbrev Ty := AsSmall.{1} (Type)

private abbrev up : Type ⥤ Ty := ((AsSmall.equiv (C := Type)) : Type ≌ AsSmall.{1} Type).functor

/-- The equivalence of binary-product shapes used by the Book product diagrams. -/
private abbrev pairShape : Discrete (ULift.{1} WalkingPair) ≌ Discrete WalkingPair :=
  Discrete.equivalence Equiv.ulift

/-! ### 1. Cartesian products -/

private theorem isProductDiagram_prod (X Y : Type) :
    IsProductDiagram (nerveConeDiagram
      ((up.mapCone (Types.binaryProductCone X Y)).whisker pairShape.functor)) :=
  (isLimitDiagram_nerveConeDiagram_whisker_iff pairShape _).2
    ⟨isLimitOfPreserves up (Types.binaryProductLimit X Y)⟩

/-! ### 2. Two identities do not form a product -/

private def diagonalFan : BinaryFan Bool Bool := BinaryFan.mk (𝟙 Bool) (𝟙 Bool)

private theorem not_isLimit_diagonalFan : IsEmpty (IsLimit diagonalFan) := by
  refine ⟨fun h ↦ ?_⟩
  let x : (Types.binaryProductCone Bool Bool).pt := (true, false)
  have hl := ConcreteCategory.congr_hom
    (h.fac (Types.binaryProductCone Bool Bool) ⟨WalkingPair.left⟩) x
  have hr := ConcreteCategory.congr_hom
    (h.fac (Types.binaryProductCone Bool Bool) ⟨WalkingPair.right⟩) x
  simp [diagonalFan] at hl hr
  rw [hl] at hr
  exact Bool.noConfusion hr

private theorem not_isProductDiagram_diagonal :
    ¬ IsProductDiagram (nerveConeDiagram ((up.mapCone diagonalFan).whisker pairShape.functor)) :=
  fun h ↦ not_isLimit_diagonalFan.false
    (isLimitOfReflects up ((isLimitDiagram_nerveConeDiagram_whisker_iff pairShape _).1 h).some)

/-! ### 3. Pullbacks of sets -/

private theorem isLimitDiagram_pullback {X Y Z : Type} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimitDiagram (nerveConeDiagram (((Types.pullbackCone f g).map up).whisker
      ((AsSmall.equiv (C := WalkingCospan)).symm : AsSmall.{1} WalkingCospan ≌ _).functor)) :=
  (isLimitDiagram_nerveConeDiagram_pullbackCone_iff _).2
    ⟨(PullbackCone.isLimitMapConeEquiv _ up).1
      (isLimitOfPreserves up (Types.pullbackLimitCone f g).isLimit)⟩

/-! ### 4. The terminal object -/

private theorem isProductDiagram_punit :
    IsProductDiagram (emptyProductCone (C := nerve Ty) (nerveEquiv.symm (up.obj PUnit))) :=
  (isProductDiagram_emptyProductCone_nerve_iff _).2
    ⟨IsTerminal.isTerminalObj up _ Types.isTerminalPUnit⟩

end

end OrdinaryNerveConesExamples

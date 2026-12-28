module

public import HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedSource
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedCoefficientSquares
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedCoefficientSquare

/-! Naturality of the comparison between the actual original cone bases. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev evaluatedBaseHom (Y : KanCat.{u}) :=
  eqToHom (congrArg functorHomotopyObj (evaluated_slice_lift J (X := X) Y))

private abbrev originalSourceBaseHom (Y : KanCat.{u}) :=
  eqToHom (congrArg functorHomotopyObj (boundedSourceBase_slice J X Y))

/-- The lifted evaluation of the literal Kan coefficient map on the original bounded base. -/
public def chartedEvaluatedCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    functorHomotopyObj (liftedOriginalEvaluationBase J (X := X) Y) ⟶
      functorHomotopyObj (liftedOriginalEvaluationBase J (X := X) Z) :=
  eqToHom (congrArg functorHomotopyObj (evaluated_slice_lift J (X := X) Y).symm) ≫
    natTransHom (liftMappingHomotopy (evaluatedPath J (X := X) f)) ≫ evaluatedBaseHom J (X := X) Z

/-- The literal constant presheaf morphism acting on the original bounded source base. -/
public def chartedSourceCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    functorHomotopyObj (originalBoundedSourceBase J (X := X) Y) ⟶
      functorHomotopyObj (originalBoundedSourceBase J (X := X) Z) :=
  eqToHom (congrArg functorHomotopyObj (boundedSourceBase_slice J X Y).symm) ≫
    natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X (constantCoefficientDiagram C f))) ≫
    originalSourceBaseHom J (X := X) Z

variable
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

private theorem inverse_square {D : Type*} [Category* D] {A B A' B' : D}
    (v : A ≅ B) (v' : A' ≅ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ v'.hom = v.hom ≫ b) :
    b ≫ v'.inv = v.inv ≫ a := by
  apply (cancel_mono v'.hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The chosen charted isomorphisms commute with the literal coefficient actions on
the original evaluated and source cone bases. -/
public theorem chartedBoundedSourceBase_naturality {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    chartedEvaluatedCoefficient J (X := X) f ≫ (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Z).hom =
      (chartedBoundedSourceBaseIso J hX I hIcof hIw dI Y).hom ≫ chartedSourceCoefficient J (X := X) f := by
  let r (A : KanCat.{u}) := eqToIso (congrArg functorHomotopyObj (pairedStrictSource_slice J hX A))
  let c (A : KanCat.{u}) := eqToIso (congrArg functorHomotopyObj (chartSource_slice_lift J hX A))
  let p (A : KanCat.{u}) : functorHomotopyObj (strictSlice J A ≫ pairedStrictSource J hX) ≅
      functorHomotopyObj (strictSlice J A ≫ UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u}) :=
    letI := pairedCompletedSlice_isIso J hX I hIcof hIw dI A
    asIso (natTransHom (pairedCompletedSlice J hX A))
  let k (A : KanCat.{u}) := (r A).symm ≪≫ p A ≪≫ (c A).symm
  let sh := natTransHom (literalStrictCoefficientPath J (X := X) f)
  let ch := natTransHom (liftMappingHomotopy (chartPath J hX f))
  have hk : sh ≫ (k Z).hom = (k Y).hom ≫ ch := by
    apply (cancel_mono (c Z).hom).1
    simpa only [k, r, p, c, Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom, asIso_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp] using
      (completedCoefficientSquare J hX f)
  have hk' : ch ≫ (k Z).inv = (k Y).inv ≫ sh := inverse_square _ _ _ _ hk
  unfold chartedBoundedSourceBaseIso chartedEvaluatedCoefficient chartedSourceCoefficient
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, asIso_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% (liftedEvaluatedToIntrinsicSlice_naturality J f),
    reassoc_of% (liftedIntrinsicToChartSlice_naturality J hX f)]
  have ht := literalStrictCoefficientPath_original J (X := X) f
  simp only [k, r, p, c, Iso.trans_inv, Iso.symm_inv, eqToIso.hom, Category.assoc,
    eqToHom_refl, Category.id_comp] at hk'
  rw [reassoc_of% hk', reassoc_of% ht.symm]

end

end HigherToposTheory.HoyoisTestSpaceNaturality

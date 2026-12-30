module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionIso
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (U : MarkedSimplicialPresheafDiagram B) (G : MarkedSimplicialPresheafDiagram D)

private def markedSharpEndExtendFamilyEquiv (K : SSet.{u}) :
    (K ⟶ markedSharpDiagramEnd ((extend i).obj U) G) ≃
      (K ⟶ markedSharpDiagramEnd U ((restrict i).obj G)) := by
  let W := sharp.obj K
  let α := markedScalarExtend i W
  letI : IsIso α := isIso_markedScalarExtend i W
  exact (markedSharpEndFamilies ((extend i).obj U) G K).trans
    (((asIso (α.app U)).symm.homCongr (Iso.refl G)).trans
      (((extendAdjunction i).homEquiv _ G).trans
        (markedSharpEndFamilies U ((restrict i).obj G) K).symm))

private theorem markedSharpEndExtendFamilyEquiv_apply {K : SSet.{u}}
    (p : K ⟶ markedSharpDiagramEnd ((extend i).obj U) G) :
    markedSharpEndFamilies U ((restrict i).obj G) K (markedSharpEndExtendFamilyEquiv i U G K p) =
      (extendAdjunction i).homEquiv _ G
        ((markedScalarExtend i (sharp.obj K)).app U ≫ markedSharpEndFamilies ((extend i).obj U) G K p) := by
  let W := sharp.obj K
  let α := markedScalarExtend i W
  let E := markedSharpEndFamilies U ((restrict i).obj G) K
  let a := extendAdjunction i
  let z := markedSharpEndFamilies ((extend i).obj U) G K p
  change E (E.symm (a.homEquiv ((markedScalarFunctor W).obj U) G (α.app U ≫ z ≫ 𝟙 G))) =
    a.homEquiv ((markedScalarFunctor W).obj U) G (α.app U ≫ z)
  rw [Category.comp_id, Equiv.apply_symm_apply]

private theorem markedSharpEndExtendFamilyEquiv_parameter {K L : SSet.{u}} (f : K ⟶ L)
    (p : L ⟶ markedSharpDiagramEnd ((extend i).obj U) G) :
    markedSharpEndExtendFamilyEquiv i U G K (f ≫ p) =
      f ≫ markedSharpEndExtendFamilyEquiv i U G L p := by
  let E := extend i
  let R := restrict i
  let a := extendAdjunction i
  let α := markedScalarExtend i (sharp.obj K)
  let α' := markedScalarExtend i (sharp.obj L)
  let s := markedScalarFunctorMapParameter (sharp.map f) U
  let t := markedScalarFunctorMapParameter (sharp.map f) (E.obj U)
  let z := markedSharpEndFamilies (E.obj U) G L p
  have h := markedScalarExtend_parameter i (sharp.obj K) (sharp.map f) U
  apply (markedSharpEndFamilies U (R.obj G) K).injective
  rw [markedSharpEndExtendFamilyEquiv_apply, markedSharpEndFamilies_parameter U,
    markedSharpEndExtendFamilyEquiv_apply, markedSharpEndFamilies_parameter ((extend i).obj U)]
  change a.homEquiv _ G (α.app U ≫ t ≫ z) = s ≫ a.homEquiv _ G (α'.app U ≫ z)
  rw [← a.homEquiv_naturality_left, ← Category.assoc, ← h, Category.assoc]

/-- The actual marked extension–restriction adjunction extends to the
original sharp mapping ends, by the canonical scalar extension mate. -/
def markedSharpEndExtensionIso :
    markedSharpDiagramEnd ((extend i).obj U) G ≅ markedSharpDiagramEnd U ((restrict i).obj G) where
  hom := markedSharpEndExtendFamilyEquiv i U G _ (𝟙 _)
  inv := (markedSharpEndExtendFamilyEquiv i U G _).symm (𝟙 _)
  hom_inv_id := by
    let P := markedSharpDiagramEnd ((extend i).obj U) G
    let Q := markedSharpDiagramEnd U ((restrict i).obj G)
    let E := markedSharpEndExtendFamilyEquiv i U G
    let l := E P (𝟙 P)
    let r := (E Q).symm (𝟙 Q)
    change l ≫ r = 𝟙 P
    apply (E P).injective
    calc
      E P (l ≫ r) = l ≫ E Q r := markedSharpEndExtendFamilyEquiv_parameter i U G l r
      _ = l := (congrArg (l ≫ ·) ((E Q).apply_symm_apply (𝟙 Q))).trans (Category.comp_id _)
      _ = E P (𝟙 P) := rfl
  inv_hom_id := by
    let P := markedSharpDiagramEnd ((extend i).obj U) G
    let Q := markedSharpDiagramEnd U ((restrict i).obj G)
    let E := markedSharpEndExtendFamilyEquiv i U G
    let r := (E Q).symm (𝟙 Q)
    change r ≫ E P (𝟙 P) = 𝟙 Q
    exact (markedSharpEndExtendFamilyEquiv_parameter i U G r (𝟙 P)).symm.trans
      ((congrArg (E Q) (Category.comp_id r)).trans ((E Q).apply_symm_apply (𝟙 Q)))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

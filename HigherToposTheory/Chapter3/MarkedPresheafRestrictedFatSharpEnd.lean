module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndExtension
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndExtension
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem markedSharpEndExtensionIso_hom_family {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (U : MarkedSimplicialPresheafDiagram B) (G : MarkedSimplicialPresheafDiagram D)
    {K : SSet.{u}} (p : K ⟶ markedSharpDiagramEnd ((extend i).obj U) G) :
    markedSharpEndFamilies U ((restrict i).obj G) K (p ≫ (markedSharpEndExtensionIso i U G).hom) =
      (extendAdjunction i).homEquiv _ G
        ((markedScalarExtend i (sharp.obj K)).app U ≫ markedSharpEndFamilies ((extend i).obj U) G K p) := by
  let E := markedSharpEndExtendFamilyEquiv i U G
  let X := markedSharpDiagramEnd ((extend i).obj U) G
  have h : E K p = p ≫ E X (𝟙 X) :=
    (congrArg (E K) (Category.comp_id p)).symm.trans
      (markedSharpEndExtendFamilyEquiv_parameter i U G p (𝟙 X))
  change markedSharpEndFamilies U ((restrict i).obj G) K (p ≫ E X (𝟙 X)) = _
  exact (congrArg (markedSharpEndFamilies U ((restrict i).obj G) K) h.symm).trans
    (markedSharpEndExtendFamilyEquiv_apply i U G p)

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F G : MarkedSimplicialPresheafDiagram D)

/-- The actual sharply parametrized mapping end of the original
cofibrant restricted marked bar into the restricted target. -/
def markedRestrictedFatSharpEnd : SSet.{u} :=
  markedSharpDiagramEnd (markedFatBar ((restrict i).obj F)) ((restrict i).obj G)

/-- The original relative left extension identifies its sharp mapping
end with the actual restricted-bar sharp end. -/
def markedRestrictedFatSharpEndIso :
    markedSharpDiagramEnd (relativeExtendedFatBar i F) G ≅ markedRestrictedFatSharpEnd i F G :=
  markedSharpEndExtensionIso i (markedFatBar ((restrict i).obj F)) G

/-- The sharp end restriction map induced by the original fat-bar
restriction and marked restriction composition. -/
def markedRestrictedFatSharpEndRelabel :
    markedRestrictedFatSharpEnd i F G ⟶ markedRestrictedFatSharpEnd (j ≫ i) F G :=
  (markedRestrictedFatSharpEndIso i F G).inv ≫
    markedSharpEndPrecomp (relativeExtendedFatBarRelabel i j F) G ≫
      (markedRestrictedFatSharpEndIso (j ≫ i) F G).hom

/-- The derived relabel on original sharp mapping spaces is exactly
restriction of the original marked families along the original bar. -/
private theorem markedRestrictedFatSharpEndRelabel_family {K : SSet.{u}}
    (t : K ⟶ markedRestrictedFatSharpEnd i F G) :
    markedSharpEndFamilies (markedFatBar ((restrict (j ≫ i)).obj F)) ((restrict (j ≫ i)).obj G) K
        (t ≫ markedRestrictedFatSharpEndRelabel i j F G) =
    markedScalarMap (sharp.obj K) (relativeExtendedFatRestrictionComparison i j F) ≫
      (markedScalarRestrictIso j (sharp.obj K) (markedFatBar ((restrict i).obj F))).hom ≫
      (restrict j).map
        (markedSharpEndFamilies (markedFatBar ((restrict i).obj F)) ((restrict i).obj G) K t) ≫
      (markedRestrictionCompositionIso i j).inv.app G := by
  let U := markedFatBar ((restrict i).obj F)
  let P := markedFatBar ((restrict (j ≫ i)).obj F)
  let W := sharp.obj K
  let a := extendAdjunction i
  let e := extendAdjunction (j ≫ i)
  let ϕ := markedRestrictedFatSharpEndIso i F G
  let ψ := markedRestrictedFatSharpEndIso (j ≫ i) F G
  let r := relativeExtendedFatBarRelabel i j F
  let p := t ≫ ϕ.inv
  let k := (markedScalarExtend i W).app U
  let k' := (markedScalarExtend (j ≫ i) W).app P
  let z := markedSharpEndFamilies ((extend i).obj U) G K p
  let Q := markedRestrictionCompositionIso i j
  let σ := (markedScalarRestrictIso j W U).hom
  let β := relativeExtendedFatRestrictionComparison i j F
  let E₀ := markedSharpEndFamilies U ((restrict i).obj G) K
  let E₁ := markedSharpEndFamilies P ((restrict (j ≫ i)).obj G) K
  have h₀ : E₀ t = a.homEquiv _ G (k ≫ z) := by
    have hp : p ≫ ϕ.hom = t := (Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) ϕ.inv_hom_id).trans (Category.comp_id _))
    exact (congrArg E₀ hp.symm).trans (markedSharpEndExtensionIso_hom_family i U G p)
  have h₁ : E₁ ((p ≫ markedSharpEndPrecomp r G) ≫ ψ.hom) =
      e.homEquiv _ G (k' ≫ markedScalarMap W r ≫ z) :=
    (markedSharpEndExtensionIso_hom_family (j ≫ i) P G (p ≫ markedSharpEndPrecomp r G)).trans
      (congrArg (fun u ↦ e.homEquiv _ G (k' ≫ u)) (markedSharpEndFamilies_precomp r G p))
  have hEq : t ≫ markedRestrictedFatSharpEndRelabel i j F G =
      (p ≫ markedSharpEndPrecomp r G) ≫ ψ.hom := by
    change t ≫ ϕ.inv ≫ markedSharpEndPrecomp r G ≫ ψ.hom =
      ((t ≫ ϕ.inv) ≫ markedSharpEndPrecomp r G) ≫ ψ.hom
    simp only [Category.assoc]
  exact (congrArg E₁ hEq).trans (h₁.trans
    ((relativeExtendedFatBarRelabel_scalarHomEquiv i j F W z).trans
      (congrArg (fun u ↦ markedScalarMap W β ≫ σ ≫ (restrict j).map u ≫ Q.inv.app G) h₀.symm)))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

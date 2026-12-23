module

public import HigherToposTheory.Chapter3.MarkedPresheafBarComposedDegreeRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarComposedDegreeRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel

public section

open CategoryTheory Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3072

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)

private theorem marked_extension_relabel_mate
    {U : MarkedSimplicialPresheafDiagram A} {W : MarkedSimplicialPresheafDiagram B}
    (t : U ⟶ (restrict j).obj W) :
    (extendAdjunction (j ≫ i)).homEquiv U ((extend i).obj W)
      ((markedExtensionCompositionIso i j).hom.app U ≫
        (extend i).map (((extendAdjunction j).homEquiv U W).symm t)) =
    t ≫ (restrict j).map ((extendAdjunction i).unit.app W) ≫
      (markedRestrictionCompositionIso i j).inv.app ((extend i).obj W) := by
  let a := extendAdjunction j
  let e := extendAdjunction i
  let d := extendAdjunction (j ≫ i)
  let L := extend i
  let R := restrict j
  let Q := markedRestrictionCompositionIso i j
  let Y := L.obj W
  let g := (a.homEquiv U W).symm t
  have h₁ : d.homEquiv U Y ((markedExtensionCompositionIso i j).hom.app U ≫ L.map g) =
      a.homEquiv U ((restrict i).obj Y) (e.homEquiv ((extend j).obj U) Y (L.map g)) ≫ Q.inv.app Y := by
    exact markedExtensionCompositionIso_homEquiv i j (L.map g)
  have h₂ : e.homEquiv ((extend j).obj U) Y (L.map g) = g ≫ e.unit.app W := by
    rw [Adjunction.homEquiv_unit]
    exact (e.unit.naturality g).symm
  have h₃ : a.homEquiv U ((restrict i).obj Y) (g ≫ e.unit.app W) = t ≫ R.map (e.unit.app W) := by
    rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply]
  exact h₁.trans ((congrArg (fun z ↦ a.homEquiv U ((restrict i).obj Y) z ≫ Q.inv.app Y) h₂).trans
    ((congrArg (· ≫ Q.inv.app Y) h₃).trans (Category.assoc _ _ _)))

variable (F : MarkedSimplicialPresheafDiagram D)

/-- Composing the original left extensions gives the same relabel as
 the direct mate in the original marked restriction adjunction. -/
theorem markedExtendedBarDegreeRelabel_eq_composed (q : SimplexCategoryᵒᵖ) :
    (markedExtendedBarDegreeRelabel i j F).app q = markedBarComposedDegreeRelabel i j F q := by
  let Q := markedRestrictionCompositionIso i j
  let U := (markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F)).obj q
  let W := (markedBarSimplicialDiagram ((restrict i).obj F)).obj q
  let d := extendAdjunction (j ≫ i)
  let h := (markedBarSimplicialRelabel j ((restrict i).obj F)).app q
  let p := (markedBarSimplicialTransport (Q.hom.app F)).app q
  let u := (restrict j).map ((extendAdjunction i).unit.app W)
  let v := Q.inv.app ((extend i).obj W)
  have composed : d.homEquiv U ((extend i).obj W) (markedBarComposedDegreeRelabel i j F q) =
      (p ≫ h) ≫ u ≫ v := by
    unfold markedBarComposedDegreeRelabel markedBarFreeExtensionRelabel
    exact marked_extension_relabel_mate i j (U := U) (W := W) (p ≫ h)
  have direct : d.homEquiv U ((extend i).obj W) ((markedExtendedBarDegreeRelabel i j F).app q) =
      p ≫ h ≫ u ≫ v := markedExtendedBarDegreeRelabel_mate i j F q
  exact (d.homEquiv U ((extend i).obj W)).injective
    (direct.trans ((Category.assoc p h (u ≫ v)).symm.trans composed.symm))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

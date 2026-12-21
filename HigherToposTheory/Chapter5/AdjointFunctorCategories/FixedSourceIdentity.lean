module
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter4.FatUndercategory
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

private abbrev Pt := (Δ[0] : SSet.{u})

/-- The identity arrow in the actual fixed-source arrow fiber. -/
def fixedSourceIdentityVertex {X : SSet.{u}} (x : X _⦋0⦌) : (fixedSourceArrows x) _⦋0⦌ :=
  SSet.yonedaEquiv ((fixedSourceArrowsHomEquiv (T := Pt) x).symm
    ⟨SSet.const x, SSet.comp_const _ _⟩)

theorem fixedSourceIdentityVertex_cylinder {X : SSet.{u}} (x : X _⦋0⦌) :
    (fixedSourceArrowsHomEquiv x (SSet.yonedaEquiv.symm (fixedSourceIdentityVertex x))).val =
      SSet.const x := by
  rw [fixedSourceIdentityVertex, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem idVertexCylinder {X : SSet.{u}} (x : X _⦋0⦌) :
    (fatUndercategoryComparison (SSet.const (X := Pt) x) ≫
      (fatUndercategoryPointIso (SSet.const (X := Pt) x)).hom).app _ (simplicialUndercategoryIdVertex x) =
      fixedSourceIdentityVertex (SSet.yonedaEquiv (SSet.const (X := Pt) x)) := by
  let p := SSet.const (X := Pt) x
  let v := simplicialUndercategoryIdVertex x
  let m := SSet.const (X := Pt) v
  have hm : SSet.yonedaEquiv m = v := SSet.yonedaEquiv_const _
  change (fatUndercategoryComparison p ≫ (fatUndercategoryPointIso p).hom).app _ v = _
  rw [← hm, ← SSet.yonedaEquiv_comp, ← Category.assoc, comp_fatUndercategoryPointIso_hom]
  apply SSet.yonedaEquiv.symm.injective
  apply (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv p)).injective
  apply Subtype.ext
  rw [Equiv.symm_apply_apply, fixedSourceIdentityVertex_cylinder]
  rw [fatUndercategoryPointHomEquiv, Equiv.trans_apply, Equiv.trans_apply,
    pointFatJoinUnderAdjunction_homEquiv]
  let b : pointFatJoinUnderLeft.obj Pt ⟶ Under.mk p :=
    pointExtensionEquiv p Pt (fatUndercategoryHomEquiv p Pt (m ≫ fatUndercategoryComparison p))
  have hb := pointFatJoinUnderHomEquiv_onCylinder b
  change (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv p)
    (pointFatJoinUnderHomEquiv Pt (Under.mk p) b)).val = pointFatJoinCylinder Pt ≫ b.right at hb
  change (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv p)
    (pointFatJoinUnderHomEquiv Pt (Under.mk p) b)).val = _
  rw [hb]
  change pointFatJoinCylinder Pt ≫ (fatJoinPointIso Pt).inv ≫
    (fatUndercategoryHomEquiv p Pt (m ≫ fatUndercategoryComparison p)).val = _
  rw [fatUndercategoryHomEquiv_comparison]
  have hId : (simplicialUndercategoryHomEquiv p Pt m).val = SSet.const x := by
    rw [simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
    change (simplicialUndercategoryVertexEquiv p
      ((simplicialUndercategoryVertexEquiv p).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  change pointFatJoinCylinder Pt ≫ (fatJoinPointIso Pt).inv ≫ fatJoinComparison Pt Pt ≫
    (simplicialUndercategoryHomEquiv p Pt m).val = _
  rw [hId]
  simp only [SSet.comp_const, p, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency true in
/-- The actual constant identity arrow is strongly initial in the strict source fiber. -/
theorem isInitial_fixedSourceIdentityVertex {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsInitial (fixedSourceArrows x) (fixedSourceIdentityVertex x) := by
  let p : Pt ⟶ X := SSet.const x
  let x₀ := SSet.yonedaEquiv p
  have hx : x₀ = x := SSet.yonedaEquiv_const _
  let v : (simplicialUndercategory p) _⦋0⦌ := simplicialUndercategoryIdVertex x
  let m : simplicialUndercategory p ⟶ fatUndercategory p := fatUndercategoryComparison p
  let e : fatUndercategory p ≅ fixedSourceArrows x₀ := fatUndercategoryPointIso p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  have h₁ : IsInitial (simplicialUndercategory p) v := isInitial_simplicialUndercategoryIdVertex x
  have h₂ : SimplicialMap.IsHInitial (m.app _ v) :=
    (isHInitial_fatUndercategoryComparison_iff p v).2 ((SimplicialMap.isHInitial_iff_isInitial v).2 h₁)
  have h₃ : IsInitial (fatUndercategory p) (m.app _ v) :=
    (SimplicialMap.isHInitial_iff_isInitial _).1 h₂
  have h₄ : IsInitial (fixedSourceArrows x₀) ((m ≫ e.hom).app _ v) :=
    (isInitial_iff_of_trivialKanFibrations (trivialKanFibrations.of_isIso e.hom)
      (m.app _ v)).1 h₃
  have h₅ : IsInitial (fixedSourceArrows x₀) (fixedSourceIdentityVertex x₀) :=
    (idVertexCylinder x) ▸ h₄
  exact hx ▸ h₅

end
end HigherToposTheory

module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointConeComponents
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointConeComponents
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalPointConePasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComponent
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

private abbrev pointPush (T : SSet.{u}) := Over.map (sharp.map (straighteningToPoint T))

private abbrev originalUnit (X : MarkedSSetOver T) :=
  markedBaseChangeUnit p (coherentRealization.map p) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) X

private abbrev intermediateProbe (X : MarkedSSetOver T) := (Over.map (sharp.map p)).obj X

private theorem homMap_comp_three {A B C D : SmallSimplicialCategory.{u}}
    {a₀ a₁ : A} {b₀ b₁ : B} {c₀ c₁ : C} {d₀ d₁ : D}
    (F : A ⟶ B) (G : B ⟶ C) (H : C ⟶ D) (K : A ⟶ D) (hK : F ≫ G ≫ H = K)
    (f₀ : F.obj a₀ = b₀) (f₁ : F.obj a₁ = b₁)
    (g₀ : G.obj b₀ = c₀) (g₁ : G.obj b₁ = c₁)
    (h₀ : H.obj c₀ = d₀) (h₁ : H.obj c₁ = d₁)
    (k₀ : K.obj a₀ = d₀) (k₁ : K.obj a₁ = d₁) :
    homMap F f₀ f₁ ≫ homMap G g₀ g₁ ≫ homMap H h₀ h₁ = homMap K k₀ k₁ := by
  let FG := F ≫ G
  have fg₀ : FG.obj a₀ = c₀ := (congrArg G.obj f₀).trans g₀
  have fg₁ : FG.obj a₁ = c₁ := (congrArg G.obj f₁).trans g₁
  have hFG := homMap_comp (H := FG) rfl f₀ f₁ g₀ g₁ fg₀ fg₁
  have hFGH : FG ≫ H = K := (Category.assoc F G H).trans hK
  rw [← Category.assoc, hFG]
  exact homMap_comp hFGH fg₀ fg₁ h₀ h₁ k₀ k₁

/-- The two successive original base-change components, followed by the
point comparison and a marked point map, agree with direct base change. -/
private theorem originalPointComponent_pasting (X : MarkedSSetOver T) (x : coherentRealization.obj T)
    (A : MarkedSSet.{u}) (P : pointStraightening.obj ((pointPush T).obj X) ⟶ constant A) :
    (component (originalUnit p X) x).hom ≫
      (component (baseChangeUnitToPoint (intermediateProbe p X)) ((coherentRealization.map p).obj x)).hom ≫
      (component (pointProbeCompare p X) ((collapse S).obj ((coherentRealization.map p).obj x))).hom ≫
      (component P ((collapse S).obj ((coherentRealization.map p).obj x))).hom =
    (component (baseChangeUnitToPoint X) x).hom ≫ (component P ((collapse T).obj x)).hom := by
  let r : X.left.obj ⟶ T := X.hom.hom
  let q := straighteningToPoint S
  let t := straighteningToPoint T
  let i := coherentRealization.map p
  let j := collapse S
  let k := collapse T
  let θ : pointCategory.{u} ⟶ pointCategory.{u} := pointLabel
  let y := i.obj x
  let z := j.obj y
  let w := k.obj x
  let h : coherentRealization.map p ≫ 𝟙 _ = 𝟙 _ ≫ i :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  let g : coherentRealization.map q ≫ θ = 𝟙 _ ≫ j := (Category.id_comp _).symm
  let e : coherentRealization.map t ≫ θ = 𝟙 _ ≫ k := (Category.id_comp _).symm
  let F := originalBaseChangeConeMap r p i (𝟙 _) (𝟙 _) h
  let G := originalBaseChangeConeMap (r ≫ p) q j (𝟙 _) θ g
  let H := pointConeCompare p X
  let K := originalBaseChangeConeMap r t k (𝟙 _) θ e
  let hF := originalBaseChangeConeMap_old r p i (𝟙 _) (𝟙 _) h x
  let vF := originalBaseChangeConeMap_apex r p i (𝟙 _) (𝟙 _) h
  let hG := originalBaseChangeConeMap_old (r ≫ p) q j (𝟙 _) θ g y
  let vG := originalBaseChangeConeMap_apex (r ≫ p) q j (𝟙 _) θ g
  let hH := coneMap_old_obj θ _ (pointConeCompareProof p X) z
  let vH := coherentRelativeConeMap_apex θ _ (pointConeCompareProof p X)
  let hK := originalBaseChangeConeMap_old r t k (𝟙 _) θ e x
  let vK := originalBaseChangeConeMap_apex r t k (𝟙 _) θ e
  let d := (coherentRelativeConeBase (r ≫ t) θ).obj
  let b := coherentRelativeConeApex (r ≫ t) θ
  let m (a : pointCategory.{u}) : (d a ⟶[SSet.{u}] b) ⟶ A.obj := (component P a).hom
  have hzw : z = w := congrArg (fun a : coherentRealization.obj T ⟶ pointCategory.{u} ↦ a.obj x) (realizedCollapse_comp p)
  have hFK : F ≫ G ≫ H = K := originalPointCone_pasting r p
  have hK' : K.obj ((coherentRelativeConeBase r (𝟙 _)).obj x) = d z :=
    hK.trans (congrArg d hzw.symm)
  have h₁ : (component (originalUnit p X) x).hom = homMap F hF vF :=
    markedBaseChangeUnit_component p i (𝟙 _) (𝟙 _) h X x
  have h₂ : (component (baseChangeUnitToPoint (intermediateProbe p X)) y).hom = homMap G hG vG :=
    markedBaseChangeUnit_component q j (𝟙 _) θ g (intermediateProbe p X) y
  have h₃ : (component (pointProbeCompare p X) z).hom = homMap H hH vH :=
    pointProbeCompare_component p X z
  have h₄ : (component (baseChangeUnitToPoint X) x).hom = homMap K hK vK :=
    markedBaseChangeUnit_component t k (𝟙 _) θ e X x
  change (component (originalUnit p X) x).hom ≫
    (component (baseChangeUnitToPoint (intermediateProbe p X)) y).hom ≫
    (component (pointProbeCompare p X) z).hom ≫ m z =
      (component (baseChangeUnitToPoint X) x).hom ≫ m w
  rw [h₁, h₂, h₃, h₄]
  calc
    _ = (homMap F hF vF ≫ homMap G hG vG ≫ homMap H hH vH) ≫ m z :=
      (congrArg (homMap F hF vF ≫ ·) (Category.assoc (homMap G hG vG) (homMap H hH vH) (m z)).symm).trans
        (Category.assoc (homMap F hF vF) (homMap G hG vG ≫ homMap H hH vH) (m z)).symm
    _ = homMap K hK' vK ≫ m z :=
      congrArg (· ≫ m z) (homMap_comp_three F G H K hFK hF vF hG vG hH vH hK' vK)
    _ = _ := homMap_postcompose_at_equal_index K vK d m hzw hK' hK

end
end HigherToposTheory

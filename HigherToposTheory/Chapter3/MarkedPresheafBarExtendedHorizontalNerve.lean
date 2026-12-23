module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalCoefficients
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativizeNative
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativizeNative
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) {n m : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (b : Fin (n + 1) → B)

private theorem markedSquare_app {A B C T : MarkedSSet.{u}} {h : A ⟶ B} {j' : B ⟶ T}
    {j : A ⟶ C} {f : C ⟶ T} (w : h ≫ j' = j ≫ f) (a : A.obj.obj d) :
    f.hom.app d (j.hom.app d a) = j'.hom.app d (h.hom.app d a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom w) d) a).symm

private theorem oldCoefficient_restrictNative
    (a : (markedBarChain ((restrict i).obj F) n b).obj.obj d) :
    markedBarNativeChainOfCoefficient d m ((restrict i).obj F) (b 0) (b ∘ k.toOrderHom)
        (restrictedOldCoefficient i F k b d a : (markedEvaluatedBarChain ((restrict i).obj F) (b 0)
          m (b ∘ k.toOrderHom)).obj.obj d) =
      restrictNativeChain i F (markedBarNativeChainOfCoefficient d n ((restrict i).obj F) (b 0) b
        ((eId SSet.{u} (b 0)).app d PUnit.unit, a)) k := by
  let G := (restrict i).obj F
  let j := b 0
  let v : (markedEvaluatedBarChain G j n b).obj.obj d := ((eId SSet.{u} j).app d PUnit.unit, a)
  let t := (SimplexCategory.toCat.map k).toFunctor
  let c := markedBarNativeChainOfCoefficient d n G j b v
  let c' := markedBarNativeChainOfCoefficient d m G j (b ∘ k.toOrderHom)
    (restrictedOldCoefficient i F k b d a)
  have h := markedBarHorizontalCoefficientMap_comp G j k b
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom h) d) v
  change c'.toEvaluation = t ⋙ c.toEvaluation at h'
  change c' = markedBarNativeChainOfEvaluation (t ⋙ c.toEvaluation)
  rw [← h', MarkedBarNativeChain.ofEvaluation_toEvaluation]

private theorem relativizeNativeInitial
    (g : (x ⟶[SSet.{u}] i.obj (b 0)).obj d)
    (a : (markedBarChain ((restrict i).obj F) n b).obj.obj d) :
    relativizeNativeChain i F g (markedBarNativeChainOfCoefficient d n ((restrict i).obj F) (b 0) b
        ((eId SSet.{u} (b 0)).app d PUnit.unit, a)) =
      markedBarRelativeChainOfCoefficient i F x d n b (markedExtendedCoefficientOfPair i F x b d g a) := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  let E := degreeFunctor i d
  let := homCategoryAtDegree B d
  let := homCategoryAtDegree D d
  change g ≫ E.map (𝟙 (b 0)) = g
  exact (congrArg (g ≫ ·) (E.map_id (b 0))).trans
    (@Category.comp_id D (homCategoryAtDegree D d) x (i.obj (b 0)) g)

private theorem relativeCoefficient_restrict
    (z : (markedExtendedBarCoefficient i F x n b).obj.obj d) :
    markedBarRelativeChainOfCoefficient i F x d m (b ∘ k.toOrderHom)
      ((extendedHorizontalCoefficientMap i F x k b).hom.app d z) =
      (markedBarRelativeChainOfCoefficient i F x d n b z).restrictHorizontal k := by
  obtain ⟨g, a⟩ := z
  change markedBarRelativeChainOfCoefficient i F x d m (b ∘ k.toOrderHom)
    ((extendedHorizontalCoefficientMap i F x k b).hom.app d (markedExtendedCoefficientOfPair i F x b d g a)) =
    (markedBarRelativeChainOfCoefficient i F x d n b (markedExtendedCoefficientOfPair i F x b d g a)).restrictHorizontal k
  rw [extendedHorizontalCoefficientMap_app, ← relativizeNativeInitial i F x d b g a]
  let c := markedBarNativeChainOfCoefficient d n ((restrict i).obj F) (b 0) b
    ((eId SSet.{u} (b 0)).app d PUnit.unit, a)
  let c' := markedBarNativeChainOfCoefficient d m ((restrict i).obj F) (b 0) (b ∘ k.toOrderHom)
    (restrictedOldCoefficient i F k b d a)
  change relativizeNativeChain i F g c' = (relativizeNativeChain i F g c).restrictHorizontal k
  exact (congrArg (relativizeNativeChain i F g) (oldCoefficient_restrictNative i F d k b a)).trans
    (relativizeNativeChain_restrict i F g c k)

/-- The horizontal operators of the original enriched left extension are
exactly the relative factorization nerve's operators in every degree. -/
theorem markedExtendedBarDegreeRelativeNerveEquiv_horizontal
    (z : ((extend i ⋙ evaluate x).obj
      ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).obj.obj d) :
    markedExtendedBarDegreeRelativeNerveEquiv i F x d m
      (((extend i ⋙ evaluate x).map ((markedBarSimplicialDiagram ((restrict i).obj F)).map k.op)).hom.app d z) =
      (SimplexCategory.toCat.map k).toFunctor ⋙ markedExtendedBarDegreeRelativeNerveEquiv i F x d n z := by
  obtain ⟨⟨b, a⟩, rfl⟩ := (markedExtendedBarDegreeCoefficientIso i F x d n).symm.toEquiv.surjective z
  let E := extend i ⋙ evaluate x
  let f := E.map ((markedBarSimplicialDiagram ((restrict i).obj F)).map k.op)
  let j := markedExtendedBarDegreeCoefficientInclusion i F x n b
  let j' := markedExtendedBarDegreeCoefficientInclusion i F x m (b ∘ k.toOrderHom)
  let h := extendedHorizontalCoefficientMap i F x k b
  let e := markedExtendedBarDegreeRelativeNerveEquiv i F x d n
  let e' := markedExtendedBarDegreeRelativeNerveEquiv i F x d m
  let t := (SimplexCategory.toCat.map k).toFunctor
  let w := (markedExtendedBarDegreeCoefficientIso i F x d n).inv ⟨b, a⟩
  change e' (f.hom.app d w) = t ⋙ e w
  have hw : w = j.hom.app d a := markedExtendedBarDegreeCoefficientIso_inv i F x d n b a
  have hc : h ≫ j' = j ≫ f := extendedHorizontalCoefficientMap_comp i F x k b
  have ha : f.hom.app d (j.hom.app d a) = j'.hom.app d (h.hom.app d a) :=
    markedSquare_app d hc a
  let c := markedBarRelativeChainOfCoefficient i F x d n b a
  let c' := markedBarRelativeChainOfCoefficient i F x d m (b ∘ k.toOrderHom) (h.hom.app d a)
  have hn : e (j.hom.app d a) = c.toRelativeCategory :=
    markedExtendedBarDegreeRelativeNerveEquiv_inclusion i F x d n b a
  have hm : e' (j'.hom.app d (h.hom.app d a)) = c'.toRelativeCategory :=
    markedExtendedBarDegreeRelativeNerveEquiv_inclusion i F x d m (b ∘ k.toOrderHom) (h.hom.app d a)
  have hr : c' = c.restrictHorizontal k := relativeCoefficient_restrict i F x d k b a
  calc
    _ = e' (f.hom.app d (j.hom.app d a)) := congrArg (e' ∘ f.hom.app d) hw
    _ = e' (j'.hom.app d (h.hom.app d a)) := congrArg e' ha
    _ = c'.toRelativeCategory := hm
    _ = (c.restrictHorizontal k).toRelativeCategory := congrArg MarkedBarRelativeChain.toRelativeCategory hr
    _ = t ⋙ c.toRelativeCategory := MarkedBarRelativeChain.restrictHorizontal_toRelativeCategory c k
    _ = t ⋙ e w := congrArg (t ⋙ ·) (hn.symm.trans (congrArg e hw).symm)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

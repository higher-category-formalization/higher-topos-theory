module

public import HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalTotal
public import HigherToposTheory.Chapter7.InternalLeftFibrationDiagonalLift
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
import all HigherToposTheory.Chapter7.InternalLeftFibrationInclusion

/-! # The localized compact comma colimit

A presheaf-side realization of the actual internal diagrams carries a locally valued
diagonal back to the source coefficient category. The chosen relative presheaf colimit
apex then gives a left exact left adjoint after applying the reflector.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.LeftExactInfinityCategories (isLeftExact_comp)
open HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise-local presheaf diagonal supplies the diagonal of the actual internal left
fibrations. Composing the relative presheaf colimit with the reflector gives a left exact
left adjoint to that internal diagonal. -/
theorem exists_leftExact_localizedInternalColimit_of_pointwise
    {J S X : SSet.{u + 1}} [X.Quasicategory] (q : J ⟶ S)
    {L : functorSimplicialSet S spaces.{u} ⟶ X} {R : X ⟶ functorSimplicialSet S spaces.{u}} {f : functorSimplicialSet J spaces.{u} ⟶ functorSimplicialSet S spaces.{u}}
    (hX : AdmitsFiniteColimits X.op)
    (hL : IsQuasicategoryLeftAdjoint L R)
    (hF : IsQuasicategoryLeftAdjoint f ((pre q).app spaces.{u}))
    (hLlex : IsLeftExact L) (hFlex : IsLeftExact f)
    (hRff : SimplicialMap.IsFullyFaithful R) (I : ((ihom (simplexCategoryNerve.{u + 1}).op).obj X) _⦋0⦌)
    (realize : (InternalLeftFibration.overSimplicialObject
      (InternalLeftFibration.imageDiagram R I) : SSet.{u + 1}) ⟶ functorSimplicialSet J spaces.{u})
    (hrealizeFF : SimplicialMap.IsFullyFaithful realize) (hrealizeLex : IsLeftExact realize)
    (d : X ⟶ (InternalLeftFibration.overSimplicialObject
      (InternalLeftFibration.imageDiagram R I) : SSet.{u + 1}))
    (hd : AreHomotopic (d ≫ realize) (R ≫ (pre q).app spaces.{u}))
    (hImage : ∀ (x : X _⦋0⦌) (k : (simplexCategoryNerve.{u + 1}).op _⦋0⦌),
      (mapHomotopyCategory R).essImage (HomotopyCategory.mk
        (((InternalLeftFibration.overSimplicialObject (InternalLeftFibration.imageDiagram R I)).ι ≫
          simplicialOvercategoryProjection (SSet.const (InternalLeftFibration.imageDiagram R I)) ≫
            evalAtVertex k (functorSimplicialSet S spaces.{u})).app (op ⦋0⦌) (d.app (op ⦋0⦌) x)))) :
    let E := (InternalLeftFibration.overSimplicialObject I : SSet.{u + 1})
    let i : E ⟶ functorSimplicialSet J spaces.{u} := by
      let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
      exact InternalLeftFibration.map (HigherToposTheory.IsQuasicategoryLeftAdjoint.isLeftExact_right hL hX) InternalLeftFibration.initialVertex I ≫ realize
    ∃ δ : X ⟶ E, AreHomotopic (δ ≫ i) (R ≫ (pre q).app spaces.{u}) ∧
      IsQuasicategoryLeftAdjoint (i ≫ f ≫ L) δ ∧ IsLeftExact (i ≫ f ≫ L) := by
  intro E i
  let hR := HigherToposTheory.IsQuasicategoryLeftAdjoint.isLeftExact_right hL hX
  let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet J spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (simplexCategoryNerve.{u + 1}).op).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (simplexCategoryNerve.{u + 1}).op).obj (functorSimplicialSet S spaces.{u})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (InternalLeftFibration.DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  let : (InternalLeftFibration.DiagramSlice (InternalLeftFibration.imageDiagram R I)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : E.Quasicategory := fullSubcategory_quasicategory _
  let : (InternalLeftFibration.overSimplicialObject (InternalLeftFibration.imageDiagram R I) :
    SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hi : SimplicialMap.IsFullyFaithful i :=
    (InternalLeftFibration.isFullyFaithful_map_overSimplicialObject hR hRff I).comp hrealizeFF
  have hiLex : IsLeftExact i := isLeftExact_comp
    (InternalLeftFibration.isLeftExact_map_overSimplicialObject hX hR I)
    hrealizeLex
  obtain ⟨δ, hδ⟩ := InternalLeftFibration.exists_diagonal_of_pointwise hR hRff
    InternalLeftFibration.initialVertex I d realize (R ≫ (pre q).app spaces.{u}) hd hImage
  refine ⟨δ, hδ, ?_, isLeftExact_comp hiLex (isLeftExact_comp hFlex hLlex)⟩
  have hComp := isQuasicategoryLeftAdjoint_comp f L ((pre q).app spaces.{u}) R hF hL
  have hId := ((SimplicialMap.isGeometricEquivalence_iff (𝟙 X)).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 X))).1
  apply isQuasicategoryLeftAdjoint_of_fullyFaithful hi hId hComp
  · simpa only [Category.comp_id] using AreHomotopic.refl (i ≫ f ≫ L)
  · simpa only [Category.id_comp] using hδ.symm

/-- For the original compact index and a chosen left exact relative colimit cone, the
pointwise-local presheaf family yields the internal colimit adjunction with that cone's
actual localized apex. -/
theorem exists_leftExact_localizedRelativeColimitApex_of_pointwise
    {J S X : SSet.{u + 1}} [X.Quasicategory]
    {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ)
    {L : functorSimplicialSet S spaces.{u} ⟶ X} {R : X ⟶ functorSimplicialSet S spaces.{u}}
    (hX : AdmitsFiniteColimits X.op)
    (hL : IsQuasicategoryLeftAdjoint L R)
    (hLlex : IsLeftExact L)
    (hRff : SimplicialMap.IsFullyFaithful R) (I : ((ihom (simplexCategoryNerve.{u + 1}).op).obj X) _⦋0⦌)
    (realize : (InternalLeftFibration.overSimplicialObject
      (InternalLeftFibration.imageDiagram R I) : SSet.{u + 1}) ⟶ functorSimplicialSet J spaces.{u})
    (hrealizeFF : SimplicialMap.IsFullyFaithful realize) (hrealizeLex : IsLeftExact realize)
    (d : X ⟶ (InternalLeftFibration.overSimplicialObject
      (InternalLeftFibration.imageDiagram R I) : SSet.{u + 1}))
    (hd : AreHomotopic (d ≫ realize) (R ≫ (pre q).app spaces.{u}))
    (hImage : ∀ (x : X _⦋0⦌) (k : (simplexCategoryNerve.{u + 1}).op _⦋0⦌),
      (mapHomotopyCategory R).essImage (HomotopyCategory.mk
        (((InternalLeftFibration.overSimplicialObject (InternalLeftFibration.imageDiagram R I)).ι ≫
          simplicialOvercategoryProjection (SSet.const (InternalLeftFibration.imageDiagram R I)) ≫
            evalAtVertex k (functorSimplicialSet S spaces.{u})).app (op ⦋0⦌) (d.app (op ⦋0⦌) x)))) :
    let D := functorSimplicialSet J spaces.{u}
    let W := functorSimplicialSet D spaces.{u}
    let b : J ⟶ W := curry ((β_ D J).hom ≫ uncurry (𝟙 D))
    let K := Over.mk q
    let Z := Over.mk (𝟙 S)
    let a : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
    ∀ c : FiberwiseColimitExtensions a Z,
      let f : D ⟶ functorSimplicialSet S spaces.{u} := curry
        ((β_ S D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S))
      IsLeftExact f →
      let E := (InternalLeftFibration.overSimplicialObject I : SSet.{u + 1})
      let i : E ⟶ functorSimplicialSet J spaces.{u} := by
        let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
        exact InternalLeftFibration.map (HigherToposTheory.IsQuasicategoryLeftAdjoint.isLeftExact_right hL hX) InternalLeftFibration.initialVertex I ≫ realize
      ∃ δ : X ⟶ E, AreHomotopic (δ ≫ i) (R ≫ (pre q).app spaces.{u}) ∧
        IsQuasicategoryLeftAdjoint (i ≫ f ≫ L) δ ∧ IsLeftExact (i ≫ f ≫ L) := by
  intro D W b K Z a c f hf E i
  exact exists_leftExact_localizedInternalColimit_of_pointwise q hX hL
    (isQuasicategoryLeftAdjoint_relativeColimitApex hq c) hLlex hf hRff I realize hrealizeFF hrealizeLex d hd hImage

end
end HigherToposTheory

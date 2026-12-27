module

public import HigherToposTheory.Chapter7.CompactCommaLocalizedInternalColimit
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalPresheafAdjunction

/-! A fully faithful left exact realization on the fixed native diagonal is enough
to apply the localized compact-comma colimit criterion to the original family. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.BisimplicialDiagonal HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The original selected colimit apex, followed by localization, is left adjoint to the
internal diagonal whenever the realization and family comparison are given on the fixed
native presheaf diagonal. The recovered realization still restricts to the supplied one. -/
theorem exists_leftExact_localizedRelativeColimitApex_of_diagonalRealization
    {J S X : SSet.{u + 1}} [X.Quasicategory]
    {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ)
    {L : functorSimplicialSet S spaces.{u} ⟶ X} {R : X ⟶ functorSimplicialSet S spaces.{u}}
    (hX : AdmitsFiniteColimits X.op)
    (hL : IsQuasicategoryLeftAdjoint L R)
    (hLlex : IsLeftExact L)
    (hRff : SimplicialMap.IsFullyFaithful R)
    (I : ((ihom (simplexCategoryNerve.{u + 1}).op).obj X) _⦋0⦌) :
    let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq.1)
    let r := relativeDiagramCoreDiagonalPresheafRestriction hq.1
    let B := (InternalLeftFibration.overSimplicialObject
      (InternalLeftFibration.imageDiagram R I) : SSet.{u + 1})
    ∀ (realize : B ⟶ functorSimplicialSet D.op spaces.{u}),
      SimplicialMap.IsFullyFaithful realize → IsLeftExact realize →
      ∀ (d : X ⟶ B),
        AreHomotopic (d ≫ realize) (R ≫ (pre q).app spaces.{u} ≫ r) →
        (∀ (x : X _⦋0⦌) (k : (simplexCategoryNerve.{u + 1}).op _⦋0⦌),
          (mapHomotopyCategory R).essImage (HomotopyCategory.mk
            (((InternalLeftFibration.overSimplicialObject (InternalLeftFibration.imageDiagram R I)).ι ≫
              simplicialOvercategoryProjection (SSet.const (InternalLeftFibration.imageDiagram R I)) ≫
                evalAtVertex k (functorSimplicialSet S spaces.{u})).app (op ⦋0⦌) (d.app (op ⦋0⦌) x)))) →
        let A := functorSimplicialSet J spaces.{u}
        let W := functorSimplicialSet A spaces.{u}
        let b : J ⟶ W := curry ((β_ A J).hom ≫ uncurry (𝟙 A))
        let K := Over.mk q
        let Z := Over.mk (𝟙 S)
        let a : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
        ∀ c : FiberwiseColimitExtensions a Z,
          let f : A ⟶ functorSimplicialSet S spaces.{u} := curry
            ((β_ S A).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S))
          IsLeftExact f →
          ∃ j : B ⟶ A,
            SimplicialMap.IsFullyFaithful j ∧ IsLeftExact j ∧ AreHomotopic (j ≫ r) realize ∧
            let E := (InternalLeftFibration.overSimplicialObject I : SSet.{u + 1})
            let i : E ⟶ A := by
              let : (functorSimplicialSet S spaces.{u}).Quasicategory :=
                functorSimplicialSet_quasicategory _ _
              exact InternalLeftFibration.map (HigherToposTheory.IsQuasicategoryLeftAdjoint.isLeftExact_right hL hX)
                InternalLeftFibration.initialVertex I ≫ j
            ∃ δ : X ⟶ E, AreHomotopic (δ ≫ i) (R ≫ (pre q).app spaces.{u}) ∧
              IsQuasicategoryLeftAdjoint (i ≫ f ≫ L) δ ∧ IsLeftExact (i ≫ f ≫ L) := by
  intro D r B realize hrealizeFF hrealizeLex d hd hImage A W b K Z a c f hf
  obtain ⟨j, hjFF, hjLex, hjComp, hj⟩ :=
    exists_relativeDiagramCoreDiagonal_realization_toOriginal hq.1 realize d R
      hrealizeFF hrealizeLex hd
  refine ⟨j, hjFF, hjLex, hjComp, ?_⟩
  exact exists_leftExact_localizedRelativeColimitApex_of_pointwise hq
    hX hL hLlex hRff I j hjFF hjLex d hj hImage c hf

end
end HigherToposTheory

module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleChartSections
public import HigherToposTheory.Chapter6.DiscreteRepresentableDensity
import all HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import all HigherToposTheory.Chapter6.GeometricMorphismsNotSmall
public import HigherToposTheory.Chapter6.SpacesSubobjectClassifier

/-! On the actual chart index, the coproduct of the point diagram is the
discrete Kan complex of geometric summands, with its actual point legs. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.RelativeNerve
open HigherToposTheory.GeometricMorphismsNotSmall

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev points (I : Type u) : (Discrete I)ᵒᵖ ⥤ Type u :=
  (Functor.const _).obj PUnit.{u + 1}

private def pointsCocone (I : Type u) : Cocone (points I) :=
  Cocone.mk I
    { app := fun a ↦ TypeCat.ofHom (fun _ ↦ a.unop.as)
      naturality := by
        intro a b f
        apply ConcreteCategory.hom_ext
        intro _
        exact Discrete.eq_of_hom f.unop }

private theorem pointsComma_initial (I : Type u) (i : I) :
    IsWeaklyContractible (nerve (StructuredArrow (Discrete.mk i) (elementsCoconeFunctor (pointsCocone I).ι))) := by
  let F := elementsCoconeFunctor (pointsCocone I).ι
  let x := (points I).elementsMk (op (Discrete.mk i)) PUnit.unit
  let a : StructuredArrow (Discrete.mk i) F := StructuredArrow.mk (Y := x) (𝟙 (Discrete.mk i))
  apply isWeaklyContractible_nerve_of_isInitial (c := a)
  refine IsInitial.ofUniqueHom (fun b ↦ ?_) (fun b f ↦ ?_)
  ·
    have hi : i = b.right.obj.unop.as := Discrete.eq_of_hom b.hom
    let g : x ⟶ b.right := ⟨(Discrete.eqToHom hi.symm).op, by
      change (_ : PUnit.{u + 1}) = _
      exact Subsingleton.elim _ _⟩
    exact StructuredArrow.homMk (f := a) (f' := b) g (Subsingleton.elim _ _)
  · apply StructuredArrow.hom_ext
    apply Functor.Elements.hom_ext
    exact Subsingleton.elim _ _

private abbrev chartIndexIso (I : Type u) :
    chartIndex I ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Discrete I)ᵒᵖ) :=
  (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso (Discrete I)).symm

/-- The chart vertex indexed by the original summand in the literal opposite,
lifted index of the chart-sections morphism. -/
def chartCoproductVertex {I : Type u} (i : I) : (chartIndex I) _⦋0⦌ :=
  (chartIndexIso I).inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op (Discrete.mk i))))

private theorem pointsKan (I : Type u) (a : (Discrete I)ᵒᵖ) :
    ((RelativeNerve.discreteDiagram (points I)).obj a).KanComplex :=
  onePointSpace.property

private abbrev pointsKanCocone (I : Type u) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Discrete I)ᵒᵖ)) ⟶ spaces.{u} :=
  strictKanCoconeNerve (discreteCocone (pointsCocone I)) (pointsKan I)
    (discreteKan I).property

/-- The actual point-inclusion cocone, on the chart index used in the
literal diagonal-product global sections. -/
def chartDiscreteCoproduct (I : Type u) : simplicialRightCone (chartIndex I) ⟶ spaces.{u} :=
  simplicialRightConeFunctor.map (chartIndexIso I).hom ≫ pointsKanCocone I

theorem chartDiscreteCoproduct_isColimit (I : Type u) : IsColimitDiagram (chartDiscreteCoproduct I) :=
  (isColimitDiagram_restrict_iff (isCofinal_of_isIso (chartIndexIso I).hom) _).1
    (isColimitDiagram_discreteCocone (pointsCocone I) (pointsComma_initial I))

theorem chartDiscreteCoproduct_diagram (I : Type u) :
    colimitConeDiagram (chartDiscreteCoproduct I) = SSet.const (spaces.ofKan onePointSpace.{u}) := by
  change simplicialRightConeDiagram.app (chartIndex I) ≫
    (simplicialRightConeFunctor.map (chartIndexIso I).hom ≫ pointsKanCocone I) = _
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
  have h : strictKanDiagramNerve (RelativeNerve.discreteDiagram (points I)) (pointsKan I) =
      SSet.const (spaces.ofKan onePointSpace.{u}) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  exact (congrArg (fun f : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Discrete I)ᵒᵖ) ⟶
      spaces.{u} ↦ (chartIndexIso I).hom ≫ f)
    ((strictKanCoconeNerve_base (discreteCocone (pointsCocone I))
      (pointsKan I) (discreteKan I).property).trans h)).trans
    (SSet.comp_const _ _)

theorem chartDiscreteCoproduct_apex (I : Type u) :
    colimitConeApex (chartDiscreteCoproduct I) = spaces.ofKan (discreteKan I) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app (chartIndex I) ≫
    (simplicialRightConeFunctor.map (chartIndexIso I).hom ≫ pointsKanCocone I)) = _
  rw [← Category.assoc, ← simplicialRightConePoint.naturality, Category.assoc]
  change SSet.yonedaEquiv (𝟙 _ ≫ simplicialRightConePoint.app _ ≫ pointsKanCocone I) = _
  rw [Category.id_comp]
  exact colimitConeApex_strictKanCoconeNerve (discreteCocone (pointsCocone I))
    (pointsKan I) (discreteKan I).property

/-- The leg at a summand is its actual point inclusion in the discrete Kan complex. -/
theorem chartDiscreteCoproduct_leg {I : Type u} (i : I) :
    (colimitConeLeg (chartDiscreteCoproduct I) (chartCoproductVertex i)).edge =
      (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)).edge := by
  have hn : coneLegArrow (chartCoproductVertex i) ≫
      simplicialRightConeFunctor.map (chartIndexIso I).hom =
    coneLegArrow ((chartIndexIso I).hom.app (op ⦋0⦌) (chartCoproductVertex i)) := by
    unfold coneLegArrow
    rw [Category.assoc, ← Functor.map_comp]
    exact congrArg (fun k : (Δ[0] : SSet.{u + 1}) ⟶ _ ↦
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map k)
      (SSet.const_comp _ _)
  rw [colimitConeLeg_edge]
  change SSet.yonedaEquiv (coneLegArrow (chartCoproductVertex i) ≫
    (simplicialRightConeFunctor.map (chartIndexIso I).hom ≫ pointsKanCocone I)) = _
  rw [← Category.assoc, hn]
  have hi : (chartIndexIso I).hom.app (op ⦋0⦌) (chartCoproductVertex i) =
      ULift.up (nerveEquiv.symm (op (Discrete.mk i))) := Iso.inv_hom_id_app_apply _ _ _
  rw [hi, strictKanCoconeNerve_leg, Equiv.apply_symm_apply]
  rfl

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

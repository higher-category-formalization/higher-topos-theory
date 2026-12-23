module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshDiagram
public import HigherToposTheory.Chapter1.FilteredOrdinaryNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalNerveHomotopy
import all HigherToposTheory.Chapter3.OrdinaryCategoryCoproductComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedExcision
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalColimits
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)

private abbrev BValues (d : SimplexCategoryᵒᵖ) := (F.diagram.presheaf.value x).obj d

private def relativeDegreeFactorizationComponents (d : SimplexCategoryᵒᵖ) :
    Over D ⥤ Discrete (BValues F x d) ⥤ Cat.{u, u} where
  obj A := Discrete.functor fun v ↦ (relativeDegreeFactorizationFunctor F x d v).obj A
  map f := Discrete.natTrans fun v ↦ (relativeDegreeFactorizationFunctor F x d v.as).map f
  map_id A := by
    apply NatTrans.ext
    funext v
    rcases v with ⟨v⟩
    exact (relativeDegreeFactorizationFunctor F x d v).map_id A
  map_comp f g := by
    apply NatTrans.ext
    funext v
    rcases v with ⟨v⟩
    exact (relativeDegreeFactorizationFunctor F x d v).map_comp f g

private def relativeTotalCatDegreeIso (d : SimplexCategoryᵒᵖ) :
    relativeDegreeFactorizationComponents F x d ⋙ colim ≅
      relativeTotalCatDiagram F x ⋙ (CategoryTheory.evaluation _ _).obj d :=
  NatIso.ofComponents
    (fun A ↦ (colimit.isColimit _).coconePointUniqueUpToIso (catUnionIsColimit
      (fun v : BValues F x d ↦ (relativeDegreeFactorizationFunctor F x d v).obj A))) (by
    intro A B f
    let T := relativeDegreeFactorizationComponents F x d
    let CA := catUnionCofan (fun v : BValues F x d ↦ (relativeDegreeFactorizationFunctor F x d v).obj A)
    let CB := catUnionCofan (fun v : BValues F x d ↦ (relativeDegreeFactorizationFunctor F x d v).obj B)
    let hA := colimit.isColimit (T.obj A)
    let hB := colimit.isColimit (T.obj B)
    let eA := hA.coconePointUniqueUpToIso (catUnionIsColimit _)
    let eB := hB.coconePointUniqueUpToIso (catUnionIsColimit _)
    change colim.map (T.map f) ≫ eB.hom = eA.hom ≫ totalDegreeFactorizationMap F x d f
    apply hA.hom_ext
    rintro ⟨v⟩
    let j : Discrete (BValues F x d) := Discrete.mk v
    change colimit.ι (T.obj A) j ≫ colim.map (T.map f) ≫ eB.hom =
      colimit.ι (T.obj A) j ≫ eA.hom ≫ totalDegreeFactorizationMap F x d f
    have h₀ : colimit.ι (T.obj A) j ≫ eA.hom = CA.inj v :=
      hA.comp_coconePointUniqueUpToIso_hom (catUnionIsColimit _) j
    have h₁ : colimit.ι (T.obj B) j ≫ eB.hom = CB.inj v :=
      hB.comp_coconePointUniqueUpToIso_hom (catUnionIsColimit _) j
    rw [← Category.assoc, colimit.ι_map, Category.assoc, h₁, ← Category.assoc, h₀]
    exact (catUnionMap_naturality (fun v ↦ (relativeDegreeFactorizationFunctor F x d v).map f) v).symm)

private theorem relativeTotalCatDiagram_preservesColimitsOfShape {J : Type u} [SmallCategory J] :
    PreservesColimitsOfShape J (relativeTotalCatDiagram F x) := by
  apply preservesColimitsOfShape_of_evaluation
  intro d
  let : PreservesColimitsOfShape J (relativeDegreeFactorizationComponents F x d) := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨v⟩
    change PreservesColimitsOfShape J (relativeDegreeFactorizationFunctor F x d v)
    let := relativeDegreeFactorizationFunctor_preservesColimits F x d v
    infer_instance
  exact preservesColimitsOfShape_of_natIso (relativeTotalCatDegreeIso F x d)

/-- The actual degreewise relative nerves preserve filtered colimits
of the original coherent labels. -/
theorem relativeTotalNerveDiagram_preservesFilteredColimitsOfShape {J : Type u}
    [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J (relativeTotalNerveDiagram F x) := by
  apply preservesColimitsOfShape_of_evaluation
  intro d
  change PreservesColimitsOfShape J
    ((relativeTotalCatDiagram F x ⋙ (CategoryTheory.evaluation _ _).obj d) ⋙ nerveFunctor.{u, u})
  let := relativeTotalCatDiagram_preservesColimitsOfShape (J := J) F x
  let := preservesColimitsOfShape_ordinaryNerve.{u} (J := J)
  infer_instance

/-- The original mixed marked diagonal of the relative nerves
preserves filtered colimits of the original labels. -/
theorem relativeTotalMixedMarkedNerve_preservesFilteredColimitsOfShape {J : Type u}
    [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J (relativeTotalMixedMarkedNerve F x) := by
  let := relativeTotalNerveDiagram_preservesFilteredColimitsOfShape (J := J) F x
  let := relativeTotalNerveDiagram_preservesFilteredColimitsOfShape (J := J) (markedCoreDiagram F) x
  let : (mixedMarkedRealization (stdSimplex ⋙ flat)).IsLeftAdjoint :=
    (mixedMarkedRealizationAdjunction _).isLeftAdjoint
  let : (mixedMarkedRealization (stdSimplex ⋙ sharp)).IsLeftAdjoint :=
    (mixedMarkedRealizationAdjunction _).isLeftAdjoint
  let : PreservesColimitsOfShape J flatWeightedDiagonalFunctor.{u} :=
    preservesColimitsOfShape_of_natIso flatMixedDiagonalNatIso
  let : PreservesColimitsOfShape J sharpDiagonal.{u} :=
    preservesColimitsOfShape_of_natIso sharpMixedDiagonalNatIso
  let T := relativeTotalArrowDiagram F x
  let : PreservesColimitsOfShape J (T ⋙ mixedDiagonalSpan.{u}) := by
    apply preservesColimitsOfShape_of_evaluation
    intro v
    cases v with
    | none =>
      change PreservesColimitsOfShape J (relativeTotalNerveDiagram (markedCoreDiagram F) x ⋙
        flatWeightedDiagonalFunctor)
      infer_instance
    | some v =>
      cases v with
      | left =>
        change PreservesColimitsOfShape J (relativeTotalNerveDiagram (markedCoreDiagram F) x ⋙ sharpDiagonal)
        infer_instance
      | right =>
        change PreservesColimitsOfShape J (relativeTotalNerveDiagram F x ⋙ flatWeightedDiagonalFunctor)
        infer_instance
  exact preservesColimitsOfShape_of_natIso ((Functor.associator T mixedDiagonalSpan colim) ≪≫
    Functor.isoWhiskerLeft T mixedDiagonalSpanColimitIso)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

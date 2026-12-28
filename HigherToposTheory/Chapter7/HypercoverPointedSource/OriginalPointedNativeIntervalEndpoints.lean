module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictKanFiber
import all HigherToposTheory.Chapter6.SpacesDescent.BifibrantSliceMappingComparison

/-! The actual native pointing interval starts at the prescribed target
point and ends at the exact image of the prescribed source point. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers BifibrantSliceMappingComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private theorem originalNativePointArrow {A B : KanCat.{u}} (f : A ⟶ B) :
    unitPoint.{u} ≫ eHomEquiv SSet.{u} f = functionSpaceDiagramPoint f.hom := by
  have ht : unitPoint.{u} = unitToPoint.{u}.inv :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [ht]
  change unitToPoint.{u}.inv ≫ eHomEquiv SSet.{u} f.hom = _
  exact (congrArg (unitToPoint.{u}.inv ≫ ·) (unitToPoint_point f.hom).symm).trans
    (Iso.inv_hom_id_assoc _ _)

private theorem originalNativeInterval_direct {B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (b : B.obj _⦋0⦌)
    (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₂ : T.obj (node 2) = B)
    (h : spaces.{u}.δ 1 T = (spacesEdgeOfHom (pointHom (Y := B) b)).edge) :
    stdSimplex.δ (1 : Fin 2) ≫ originalNativeInterval T h₀ h₂ =
      functionSpaceDiagramPoint (pointHom (Y := B) b).hom := by
  let k := congrArg₂ (fun X Y : KanCat.{u} => X ⟶[SSet.{u}] Y) h₀ h₂
  let e := spaces.{u}.δ 1 T
  have hpoint (s : spaces.{u} _⦋1⦌)
      (p : s.obj (node 0) = onePointSpace.{u}) (q : s.obj (node 1) = B)
      (hs : s = (spacesEdgeOfHom (pointHom (Y := B) b)).edge) :
      (unitPoint.{u} ≫ eHomEquiv SSet.{u} (simplicialNerveEdgeHom s)) ≫
        eqToHom (congrArg₂ (fun X Y : KanCat.{u} => X ⟶[SSet.{u}] Y) p q) =
      functionSpaceDiagramPoint (pointHom (Y := B) b).hom := by
    subst s
    change (unitPoint.{u} ≫ eHomEquiv SSet.{u} (simplicialNerveEdgeHom
      ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointHom (Y := B) b))))) ≫
        𝟙 _ = _
    rw [Category.comp_id, simplicialNerveEdgeHom_ordinaryToSimplicialNerve]
    exact originalNativePointArrow _
  change stdSimplex.δ (1 : Fin 2) ≫ nativeTriangleInterval T ≫ eqToHom k = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom k) (nativeTriangleInterval_endpoints T).1).trans (hpoint e h₀ h₂ h))

private theorem originalNativeInterval_composite {A B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (a : A.obj _⦋0⦌) (f : A ⟶ B)
    (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₂ : T.obj (node 2) = B)
    (he : spaces.{u}.δ 2 T = (spacesEdgeOfHom (pointHom (Y := A) a)).edge)
    (hf : spaces.{u}.δ 0 T = (spacesEdgeOfHom f).edge) :
    stdSimplex.δ (0 : Fin 2) ≫ originalNativeInterval T h₀ h₂ =
      functionSpaceDiagramPoint ((pointHom (Y := A) a).hom ≫ f.hom) := by
  let k := congrArg₂ (fun X Y : KanCat.{u} => X ⟶[SSet.{u}] Y) h₀ h₂
  let e := spaces.{u}.δ 2 T
  let d := spaces.{u}.δ 0 T
  have hpoint (s t : spaces.{u} _⦋1⦌) (hst : s.obj (node 1) = t.obj (node 0))
      (p : s.obj (node 0) = onePointSpace.{u}) (q : t.obj (node 1) = B)
      (hs : s = (spacesEdgeOfHom (pointHom (Y := A) a)).edge) (ht : t = (spacesEdgeOfHom f).edge) :
      (unitPoint.{u} ≫ eHomEquiv SSet.{u} (simplicialNerveEdgeHom s ≫ eqToHom hst ≫ simplicialNerveEdgeHom t)) ≫
        eqToHom (congrArg₂ (fun X Y : KanCat.{u} => X ⟶[SSet.{u}] Y) p q) =
      functionSpaceDiagramPoint ((pointHom (Y := A) a).hom ≫ f.hom) := by
    subst s t
    change (unitPoint.{u} ≫ eHomEquiv SSet.{u}
      (simplicialNerveEdgeHom ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (pointHom (Y := A) a))) ≫ 𝟙 A ≫
        simplicialNerveEdgeHom ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f)))) ≫ 𝟙 _ = _
    have he' := simplicialNerveEdgeHom_ordinaryToSimplicialNerve (pointHom (Y := A) a)
    have hf' := simplicialNerveEdgeHom_ordinaryToSimplicialNerve f
    have hh := congrArg₂ (fun (h : onePointSpace.{u} ⟶ A) (j : A ⟶ B) => h ≫ 𝟙 A ≫ j) he' hf'
    exact (Category.comp_id _).trans
      ((congrArg (fun h : onePointSpace.{u} ⟶ B => unitPoint.{u} ≫ eHomEquiv SSet.{u} h)
        (hh.trans (congrArg ((pointHom (Y := A) a) ≫ ·) (Category.id_comp f)))).trans
        (originalNativePointArrow (pointHom (Y := A) a ≫ f)))
  change stdSimplex.δ (0 : Fin 2) ≫ nativeTriangleInterval T ≫ eqToHom k = _
  have h := nativeTriangleInterval_endpoints T
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom k) h.2).trans ?_)
  have hp := hpoint e d rfl h₀ h₂ he hf
  change (unitPoint.{u} ≫ eHomEquiv SSet.{u} (simplicialNerveEdgeHom e ≫ 𝟙 _ ≫ simplicialNerveEdgeHom d)) ≫
    eqToHom k = _ at hp
  exact (congrArg
    (fun h : T.obj (node 0) ⟶ T.obj (node 2) =>
      (unitPoint.{u} ≫ eHomEquiv SSet.{u} h) ≫ eqToHom k)
    (congrArg (simplicialNerveEdgeHom e ≫ ·) (Category.id_comp (simplicialNerveEdgeHom d)).symm)).trans hp

end
end HigherToposTheory.HoyoisEquivalenceRecognition

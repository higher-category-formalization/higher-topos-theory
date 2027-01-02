module

public import HigherToposTheory.Chapter1.WeakContractibility
public import Mathlib.Topology.Category.TopCat.ULift

import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

/-!
# Geometric realization and universe lift

The private density lemma adapts the converse of Mathlib's
[`isLeftKanExtension_along_shrinkYoneda_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/RestrictedYoneda.lean#L221-L232)
to the lifted Yoneda embedding and a target category with larger hom types.

For the adapted portion: Copyright (c) 2026 Joël Riou. All rights reserved.
Authors: Joël Riou, Bhavik Mehta.
Released under Apache 2.0 as described in `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory

/-- The canonical identification of the universe lift of a representable
simplicial set with the representable in the larger universe. -/
def stdSimplexULiftIso :
    SSet.stdSimplex.{u} ⋙ SSet.uliftFunctor.{v,u} ≅ SSet.stdSimplex.{max u v} :=
  NatIso.ofComponents (fun n ↦
    NatIso.ofComponents (fun m ↦
      (show ULift.{v} (ULift.{u} (m.unop ⟶ n)) ≃ ULift.{max u v} (m.unop ⟶ n) from
        { toFun := fun f ↦ ⟨f.down.down⟩
          invFun := fun f ↦ ⟨⟨f.down⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }).toIso)
      (fun _ ↦ rfl))
    (fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))

/-- Identifying the universe lift of a topological simplex with the simplex in
the larger universe uses the two presentations of the same space of barycentric coordinates. -/
noncomputable def topSimplexULiftIso :
    SimplexCategory.toTop.{max u v} ≅
      SimplexCategory.toTop.{u} ⋙ TopCat.uliftFunctor.{v,u} :=
  NatIso.ofComponents (fun n ↦ TopCat.isoOfHomeo
    <| (TopCat.uliftFunctorObjHomeo.{max u v} (SimplexCategory.toTop₀.obj n)).symm.trans
      ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj n)).trans
        (TopCat.uliftFunctorObjHomeo.{v} (SimplexCategory.toTop.{u}.obj n))))
    (fun _ ↦ TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))

private noncomputable abbrev realizedULift := SSet.uliftFunctor.{v,u} ⋙ SSet.toTop.{max u v}

private noncomputable abbrev uliftRealized := SSet.toTop.{u} ⋙ TopCat.uliftFunctor.{v,u}

private noncomputable def realizedULiftSimplex :
    SSet.stdSimplex.{u} ⋙ realizedULift.{u,v} ≅ SimplexCategory.toTop.{max u v} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight stdSimplexULiftIso.{u,v} _ ≪≫ SSet.toTopSimplex

private noncomputable def uliftRealizedSimplex :
    SSet.stdSimplex.{u} ⋙ uliftRealized.{u,v} ≅
      SimplexCategory.toTop.{u} ⋙ TopCat.uliftFunctor.{v,u} :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight SSet.toTopSimplex _

local instance : PreservesColimitsOfSize.{0,u} SSet.uliftFunctor.{v,u} where
  preservesColimitsOfShape {J} _ := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance

-- Apply Yoneda density in the source universe, while allowing the target
-- category to have larger hom types.
private theorem isLeftKanExtension_stdSimplex_of_preservesColimits
    {L : SSet.{u} ⥤ TopCat.{max u v}} {A : SimplexCategory ⥤ TopCat.{max u v}}
    (e : SSet.stdSimplex.{u} ⋙ L ≅ A) [PreservesColimitsOfSize.{0,u} L] :
    L.IsLeftKanExtension e.inv := by
  refine Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
    (E := Functor.LeftExtension.mk _ e.inv) (fun P ↦ ?_)
  refine (IsColimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm)
    ((Functor.LeftExtension.mk L e.inv).coconeAt P)
    (L.mapCocone ((Functor.LeftExtension.mk (𝟭 SSet.{u})
      SSet.stdSimplex.rightUnitor.inv).coconeAt P))
    (Cocone.ext (Iso.refl _))).symm (isColimitOfPreserves L (denseAtUliftYoneda.{u} P))

private noncomputable def geometricRealizationULiftIsoData :
    { e : realizedULift.{u,v} ≅ uliftRealized.{u,v} //
      realizedULiftSimplex.{u,v}.inv ≫ Functor.whiskerLeft SSet.stdSimplex e.hom =
        topSimplexULiftIso.{u,v}.hom ≫ uliftRealizedSimplex.{u,v}.inv } := by
  letI : realizedULift.{u,v}.IsLeftKanExtension realizedULiftSimplex.{u,v}.inv :=
    isLeftKanExtension_stdSimplex_of_preservesColimits realizedULiftSimplex.{u,v}
  letI : uliftRealized.{u,v}.IsLeftKanExtension uliftRealizedSimplex.{u,v}.inv :=
    isLeftKanExtension_stdSimplex_of_preservesColimits uliftRealizedSimplex.{u,v}
  exact ⟨Functor.leftKanExtensionUniqueOfIso _ realizedULiftSimplex.inv topSimplexULiftIso _
    uliftRealizedSimplex.inv, Functor.descOfIsLeftKanExtension_fac _ _ _ _⟩

/-- Geometric realization commutes with lifting the universe of a simplicial set. -/
noncomputable def geometricRealizationULiftIso :
    SSet.uliftFunctor.{v,u} ⋙ SSet.toTop.{max u v} ≅
      SSet.toTop.{u} ⋙ TopCat.uliftFunctor.{v,u} :=
  geometricRealizationULiftIsoData.{u,v}.val

private theorem stdSimplexULiftIso_inv_app_comp_map_yoneda {X : SSet.{u}} {n : SimplexCategory}
    (x : X.obj (Opposite.op n)) :
    stdSimplexULiftIso.{u,v}.inv.app n ≫
      SSet.uliftFunctor.{v,u}.map (SSet.yonedaEquiv.symm x) =
    SSet.yonedaEquiv.symm
      (ULift.up.{v} x : (SSet.uliftFunctor.{v,u}.obj X).obj (Opposite.op n)) :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- The realization isomorphism carries the realized generator of a lifted simplex
to the universe lift of the original generator, using the topological simplex comparison. -/
theorem geometricRealizationULiftIso_on_simplex {X : SSet.{u}} {n : SimplexCategory}
    (x : X.obj (Opposite.op n)) :
    SSet.toTopSimplex.{max u v}.inv.app n ≫
        SSet.toTop.{max u v}.map (SSet.yonedaEquiv.symm
          (ULift.up.{v} x : (SSet.uliftFunctor.{v,u}.obj X).obj (Opposite.op n))) ≫
        geometricRealizationULiftIso.{u,v}.hom.app X =
      topSimplexULiftIso.{u,v}.hom.app n ≫ TopCat.uliftFunctor.{v,u}.map
        (SSet.toTopSimplex.{u}.inv.app n ≫ SSet.toTop.{u}.map (SSet.yonedaEquiv.symm x)) := by
  have h := NatTrans.congr_app geometricRealizationULiftIsoData.{u,v}.property n
  change (SSet.toTopSimplex.{max u v}.inv.app n ≫
      SSet.toTop.{max u v}.map (stdSimplexULiftIso.{u,v}.inv.app n)) ≫
      geometricRealizationULiftIso.{u,v}.hom.app (SSet.stdSimplex.{u}.obj n) =
    topSimplexULiftIso.{u,v}.hom.app n ≫
      TopCat.uliftFunctor.{v,u}.map (SSet.toTopSimplex.{u}.inv.app n) at h
  have hn := geometricRealizationULiftIso.{u,v}.hom.naturality (SSet.yonedaEquiv.symm x)
  change SSet.toTop.{max u v}.map (SSet.uliftFunctor.{v,u}.map (SSet.yonedaEquiv.symm x)) ≫
      geometricRealizationULiftIso.{u,v}.hom.app X =
    geometricRealizationULiftIso.{u,v}.hom.app (SSet.stdSimplex.{u}.obj n) ≫
      TopCat.uliftFunctor.{v,u}.map (SSet.toTop.{u}.map (SSet.yonedaEquiv.symm x)) at hn
  rw [← stdSimplexULiftIso_inv_app_comp_map_yoneda.{u,v} x, Functor.map_comp,
    Category.assoc, hn, ← Category.assoc, ← Category.assoc, h, Category.assoc,
    ← Functor.map_comp]

private theorem isWeakHomotopyEquivalence_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsWeakHomotopyEquivalence (e : C(X, Y)) := by
  let h := e.toHomotopyEquiv
  exact isWeakHomotopyEquivalence_of_homotopyInverse h.toFun h.invFun
    h.left_inv.some h.right_inv.some

/-- A geometric realization and the realization of its simplicial universe lift
are homeomorphic, with carriers in the original and the larger universe respectively. -/
noncomputable def geometricRealizationULiftHomeomorph (X : SSet.{u}) :
    SSet.toTop.obj X ≃ₜ SSet.toTop.obj (SSet.uliftFunctor.{v,u}.obj X) :=
  (TopCat.uliftFunctorObjHomeo.{v} (SSet.toTop.obj X)).trans
    (TopCat.homeoOfIso (geometricRealizationULiftIso.{u,v}.app X).symm)

/-- The geometric realization homeomorphism commutes with the realizations of
a map and its simplicial universe lift. -/
theorem geometricRealizationULiftHomeomorph_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SSet.toTop.map (SSet.uliftFunctor.{v,u}.map f)).hom.comp
        (geometricRealizationULiftHomeomorph.{u,v} X) =
      (geometricRealizationULiftHomeomorph.{u,v} Y : C(_, _)).comp (SSet.toTop.map f).hom := by
  have h := geometricRealizationULiftIso.{u,v}.inv.naturality f
  ext x
  exact (ConcreteCategory.congr_hom h (TopCat.uliftFunctorObjHomeo.{v} (SSet.toTop.obj X) x)).symm

/-- Lifting a simplicial map to a larger universe preserves and reflects
the geometric weak homotopy equivalence property. -/
theorem simplicialGeometricWeakEquivalences_ulift_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences (SSet.uliftFunctor.{v,u}.map f) ↔
      simplicialGeometricWeakEquivalences f := by
  have hx := isWeakHomotopyEquivalence_homeomorph (geometricRealizationULiftHomeomorph.{u,v} X)
  have hy := isWeakHomotopyEquivalence_homeomorph (geometricRealizationULiftHomeomorph.{u,v} Y)
  change IsWeakHomotopyEquivalence (SSet.toTop.map (SSet.uliftFunctor.{v,u}.map f)).hom ↔
    IsWeakHomotopyEquivalence (SSet.toTop.map f).hom
  rw [← hx.comp_right_iff_of_surjective (geometricRealizationULiftHomeomorph.{u,v} X).surjective,
    geometricRealizationULiftHomeomorph_naturality, hy.comp_left_iff]

/-- A simplicial set is weakly contractible if and only if its universe lift is. -/
theorem isWeaklyContractible_ulift_iff (X : SSet.{u}) :
    IsWeaklyContractible (SSet.uliftFunctor.{v,u}.obj X) ↔ IsWeaklyContractible X := by
  let e := stdSimplexULiftIso.{u,v}.app (SimplexCategory.mk 0)
  let f := SSet.stdSimplex.isTerminalObj₀.from X
  have h : SSet.stdSimplex.isTerminalObj₀.from (SSet.uliftFunctor.{v,u}.obj X) =
      SSet.uliftFunctor.{v,u}.map f ≫ e.hom := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  change simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from _) ↔
    simplicialGeometricWeakEquivalences f
  rw [h, ← simplicialGeometricWeakEquivalences_ulift_iff.{u,v} f]
  change IsWeakHomotopyEquivalence (SSet.toTop.map (_ ≫ e.hom)).hom ↔
    IsWeakHomotopyEquivalence (SSet.toTop.map _).hom
  rw [Functor.map_comp]
  exact (isWeakHomotopyEquivalence_homeomorph
    (TopCat.homeoOfIso (SSet.toTop.mapIso e))).comp_left_iff _

end HigherToposTheory

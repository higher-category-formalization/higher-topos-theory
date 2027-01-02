module

public import HigherToposTheory.Chapter3.SharpMappingColimitComparison
public import HigherToposTheory.Chapter1.InverseKanHomotopyInvariance
import all HigherToposTheory.Chapter3.SharpMappingColimitComparison
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite Order SSet
open HigherToposTheory.InverseLimitMatching
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}} {J : Type v} [LinearOrder J] [WellFoundedLT J]
  [HasLimitsOfSize.{v, v} SSet.{u}]

omit [WellFoundedLT J] in
private theorem isIso_matchingMap_sharp_of_limit (F : J ⥤ MarkedSSetOver S) [F.IsWellOrderContinuous]
    (j : J) (hj : IsSuccLimit j) (Y : MarkedSSetOver S) :
    IsIso (matchingMap (F.op ⋙ sharpMapOverPrecompFunctor Y) j) := by
  let L := F.op ⋙ sharpMapOverPrecompFunctor Y
  let h := isLimit_sharpMapOverFunctor_of_isColimit Y (F.isColimitOfIsWellOrderContinuous j hj)
  let e : L.obj (op j) ≅ matchingObject L j := h.conePointUniqueUpToIso (limit.isLimit _)
  have w : matchingMap L j = e.hom := by
    apply limit.hom_ext
    intro k
    rw [matchingMap_π]
    exact (IsLimit.conePointUniqueUpToIso_hom_comp h (limit.isLimit _) k).symm
  rw [w]
  infer_instance

omit [WellFoundedLT J] in
private theorem fibration_matchingMap_sharp (F : J ⥤ MarkedSSetOver S) [F.IsWellOrderContinuous]
    (hF : ∀ {i j : J} (h : i ⋖ j), cofibrationsOver S (F.map (homOfLE h.lt.le)))
    {X : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (j : J) :
    Fibration (matchingMap
      (F.op ⋙ sharpMapOverPrecompFunctor (MarkedSSetOver.mk (natural p hp) p)) j) := by
  let Y := MarkedSSetOver.mk (natural p hp) p
  let L := F.op ⋙ sharpMapOverPrecompFunctor Y
  change Fibration (matchingMap L j)
  apply fibration_matchingMap_of_cases L j
  · exact fun hj ↦ isIso_matchingMap_sharp_of_limit F j hj Y
  · exact fun _ ↦ (isGreatest_kanSubcomplex_sharpMapOver_natural (F.obj j) hp).1
  · intro i hi
    exact fibration_sharpMapOverPrecomp_natural _ (hF hi) hp

/-- Continuous well-ordered marked slice diagrams have the same transfinite
comparison property as countable towers, using their actual sharp mapping tests. -/
theorem isCartesianEquivalence_of_markedSliceWellOrderedColimitComparison
    {F G : J ⥤ MarkedSSetOver S} [F.IsWellOrderContinuous] [G.IsWellOrderContinuous] (a : F ⟶ G)
    {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d) (k : c.pt ⟶ d.pt)
    (hk : ∀ j, c.ι.app j ≫ k = a.app j ≫ d.ι.app j)
    (hF : ∀ {i j : J} (h : i ⋖ j), cofibrationsOver S (F.map (homOfLE h.lt.le)))
    (hG : ∀ {i j : J} (h : i ⋖ j), cofibrationsOver S (G.map (homOfLE h.lt.le)))
    (ha : ∀ j, IsCartesianEquivalence (a.app j)) : IsCartesianEquivalence k := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro X p hp
  let Y := MarkedSSetOver.mk (natural p hp) p
  let C := (sharpMapOverPrecompFunctor Y).mapCone c.op
  let D := (sharpMapOverPrecompFunctor Y).mapCone d.op
  have kan (P : MarkedSSetOver S) : (sharpMapOver P Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural P hp).1
  let : C.pt.KanComplex := kan c.pt
  let : D.pt.KanComplex := kan d.pt
  let L := sharpMapOverNatTrans a Y
  let e : (Set.univ : Set J)ᵒᵖ ≌ Jᵒᵖ := (OrderIso.Set.univ (α := J)).equivalence.op
  let R := restrictMap L (Set.univ : Set J)
  let : (C.whisker e.functor).pt.KanComplex := kan c.pt
  let : (D.whisker e.functor).pt.KanComplex := kan d.pt
  have hh : HasSimplicialHomotopyInverse (limMap R) :=
    hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams L
      (fun j ↦ kan (G.obj j)) (fun j ↦ kan (F.obj j))
      (fibration_matchingMap_sharp G hG hp) (fibration_matchingMap_sharp F hF hp)
      (fun j ↦ (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 (ha j) p hp) isLowerSet_univ
  exact hasSimplicialHomotopyInverse_of_coneCompare
    ((isLimit_sharpMapOverFunctor_of_isColimit Y hd).whiskerEquivalence e)
    ((isLimit_sharpMapOverFunctor_of_isColimit Y hc).whiskerEquivalence e) R
    (sharpMapOverPrecomp k Y) (fun j ↦ sharpMapOverNatTrans_naturality a k hk Y (e.functor.obj j)) hh

end

end HigherToposTheory.MarkedSSet

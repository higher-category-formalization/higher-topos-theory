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
  by_cases hj : IsSuccLimit j
  · let : IsIso (matchingMap L j) := isIso_matchingMap_sharp_of_limit F j hj Y
    infer_instance
  · rcases not_isSuccLimit_iff.1 hj with hmin | hsucc
    · let : IsEmpty (Set.Iio j)ᵒᵖ :=
        ⟨fun a ↦ not_lt_of_ge (hmin a.unop.property.le) a.unop.property⟩
      let t : IsTerminal (matchingObject L j) :=
        (isLimitEquivIsTerminalOfIsEmpty SSet.{u} (J := (Set.Iio j)ᵒᵖ)
          (limit.cone (restrict L (Set.Iio j)))).1 (limit.isLimit _)
      have hK : (L.obj (op j)).KanComplex :=
        (isGreatest_kanSubcomplex_sharpMapOver_natural (F.obj j) hp).1
      exact (isFibrant_iff_of_isTerminal _ t).1 hK
    · obtain ⟨i, hi⟩ : ∃ i, i ⋖ j := by simpa only [IsSuccPrelimit, not_forall, not_not] using hsucc
      let k : Set.Iio j := ⟨i, hi.lt⟩
      let t : IsInitial (op k) := IsInitial.ofUniqueHom (fun x ↦
        (homOfLE (show x.unop ≤ k from le_of_not_gt (fun h ↦ hi.2 h x.unop.property))).op)
        (fun _ _ ↦ Subsingleton.elim _ _)
      let q := limit.π (restrict L (Set.Iio j)) (op k)
      let : IsIso q := (limit.isLimit _).isIso_π_app_of_isInitial _ t
      have w : matchingMap L j ≫ q = L.map (homOfLE hi.lt.le).op := matchingMap_π L j (op k)
      have hf : Fibration (L.map (homOfLE hi.lt.le).op) :=
        fibration_sharpMapOverPrecomp_natural _ (hF hi) hp
      exact ((SSet.modelCategoryQuillen.fibration_iff _).2
        ((SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ q).1
          ((SSet.modelCategoryQuillen.fibration_iff _).1 (w.symm ▸ hf))))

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

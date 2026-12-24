module

public import HigherToposTheory.Chapter3.MarkedSliceMappingGluing
public import HigherToposTheory.Chapter1.InverseKanHomotopyInvariance
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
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
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {S : SSet.{u}} (X Y : MarkedSSetOver S)

private theorem mono_sharpMappingSource_map_left {A B : Over S} (f : A ⟶ B) (hf : Mono f.left) :
    Mono ((sharpMappingSource X).map f).left := by
  let P : Over S ⥤ MarkedSSetOver S := Over.post sharp
  let p := X.hom
  have h : Mono (sharp.map f.left) := (forget.mono_map_iff_mono _).1 hf
  let : Mono (P.map f).left := h
  let : Mono (P.map f) := Over.mono_of_mono_left _
  have H : Mono ((Over.pullback p).map (P.map f)).left := Over.mono_left_of_mono _
  exact H

private abbrev sharpSourceHom := (sharpMappingSource X).op ⋙ sharpMapOverPrecompFunctor Y

variable {J : Type v} [LinearOrder J] [HasLimitsOfSize.{v, v} SSet.{u}]
  [HasColimitsOfSize.{v, v} (Type u)]

/-- The inverse sharp mapping diagram of the actual marked pullback
sources takes the original colimit cone to a limit cone. -/
private def isLimit_sharpSourceHom_of_isColimit (F : J ⥤ Over S)
    {c : Cocone F} (hc : IsColimit c) :
    IsLimit ((sharpSourceHom X Y).mapCone c.op) := by
  let M := sharpMappingSource X
  let H := sharpMapOverPrecompFunctor Y
  let : PreservesColimitsOfShape J M := sharpMappingSource_preservesColimitsOfShape X
  let c' := M.mapCocone c
  have hc' : IsColimit c' := isColimitOfPreserves M hc
  exact isLimit_sharpMapOverFunctor_of_isColimit Y hc'

private theorem isIso_matchingMap_sharpSourceHom_limit (F : J ⥤ Over S) [F.IsWellOrderContinuous]
    (j : J) (hj : IsSuccLimit j) :
    IsIso (matchingMap (F.op ⋙ sharpSourceHom X Y) j) := by
  let M := sharpMappingSource X
  let H := sharpMapOverPrecompFunctor Y
  let L := F.op ⋙ M.op ⋙ H
  let : PreservesColimitsOfShape (Set.Iio j) M := sharpMappingSource_preservesColimitsOfShape X
  let hc := F.isColimitOfIsWellOrderContinuous j hj
  let h := isLimit_sharpMapOverFunctor_of_isColimit Y (isColimitOfPreserves M hc)
  let e : L.obj (op j) ≅ matchingObject L j := h.conePointUniqueUpToIso (limit.isLimit _)
  have w : matchingMap L j = e.hom := by
    apply limit.hom_ext
    intro k
    rw [matchingMap_π]
    exact (IsLimit.conePointUniqueUpToIso_hom_comp h (limit.isLimit _) k).symm
  change IsIso (matchingMap L j)
  rw [w]
  infer_instance

/-- On the original source tower the matching maps are Kan fibrations.
At successors the comparison is actual restriction across the marked
pullback of the base monomorphism. -/
private theorem fibration_matchingMap_sharpSourceHom
    (F : J ⥤ Over S) [F.IsWellOrderContinuous]
    (hF : ∀ {i j : J} (h : i ⋖ j), Mono (F.map (homOfLE h.lt.le)).left)
    (hY : markedAnodyne.rlp Y.hom) (j : J) :
    Fibration (matchingMap (F.op ⋙ sharpSourceHom X Y) j) := by
  let L := F.op ⋙ sharpSourceHom X Y
  change Fibration (matchingMap L j)
  by_cases hj : IsSuccLimit j
  · let : IsIso (matchingMap L j) := isIso_matchingMap_sharpSourceHom_limit X Y F j hj
    infer_instance
  · rcases not_isSuccLimit_iff.1 hj with hmin | hsucc
    · let : IsEmpty (Set.Iio j)ᵒᵖ :=
        ⟨fun a ↦ not_lt_of_ge (hmin a.unop.property.le) a.unop.property⟩
      let t : IsTerminal (matchingObject L j) :=
        (isLimitEquivIsTerminalOfIsEmpty SSet.{u} (J := (Set.Iio j)ᵒᵖ)
          (limit.cone (InverseLimitMatching.restrict L (Set.Iio j)))).1 (limit.isLimit _)
      let W := (sharpMappingSource X).obj (F.obj j)
      have hK : (L.obj (op j)).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver W hY).1
      exact (isFibrant_iff_of_isTerminal _ t).1 hK
    · obtain ⟨i, hi⟩ : ∃ i, i ⋖ j := by simpa only [IsSuccPrelimit, not_forall, not_not] using hsucc
      let k : Set.Iio j := ⟨i, hi.lt⟩
      let t : IsInitial (op k) := IsInitial.ofUniqueHom (fun x ↦
        (homOfLE (show x.unop ≤ k from le_of_not_gt (fun h ↦ hi.2 h x.unop.property))).op)
        (fun _ _ ↦ Subsingleton.elim _ _)
      let q := limit.π (InverseLimitMatching.restrict L (Set.Iio j)) (op k)
      let : IsIso q := (limit.isLimit _).isIso_π_app_of_isInitial _ t
      have w : matchingMap L j ≫ q = L.map (homOfLE hi.lt.le).op := matchingMap_π L j (op k)
      let f := F.map (homOfLE hi.lt.le)
      let g := (sharpMappingSource X).map f
      have hg : Mono g.left := mono_sharpMappingSource_map_left X f (hF hi)
      have hcof : cofibrations g.left := (cofibrations_iff _).2 ((forget.mono_map_iff_mono _).2 hg)
      have hf : Fibration (L.map (homOfLE hi.lt.le).op) := fibration_sharpMapOverPrecomp g hcof hY
      exact (SSet.modelCategoryQuillen.fibration_iff _).2
        ((SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ q).1
          ((SSet.modelCategoryQuillen.fibration_iff _).1 (w.symm ▸ hf)))

end
end HigherToposTheory.MarkedSSet

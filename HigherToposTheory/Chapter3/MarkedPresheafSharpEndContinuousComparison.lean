module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndColimits
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
public import HigherToposTheory.Chapter1.InverseKanHomotopyInvariance
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
import all HigherToposTheory.Chapter3.SharpMappingColimitComparison
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite Order SSet
open HigherToposTheory.InverseLimitMatching
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {D : SmallSimplicialCategory.{u}} {J : Type v} [LinearOrder J]
  [HasLimitsOfSize.{v, v} SSet.{u}] [HasColimitsOfSize.{v, v} MarkedSSet.{u}]

local notation "MD" => MarkedSimplicialPresheafDiagram D

private theorem isIso_matchingMap_sharpEnd_of_limit (F : J ⥤ MD) [F.IsWellOrderContinuous]
    (j : J) (hj : IsSuccLimit j) (Y : MD) :
    IsIso (matchingMap (F.op ⋙ markedSharpEndSourceFunctor Y) j) := by
  let T := markedSharpEndSourceFunctor Y
  let L := F.op ⋙ T
  let h := isLimit_markedSharpEndSourceFunctor_of_isColimit Y (F.isColimitOfIsWellOrderContinuous j hj)
  let e : L.obj (op j) ≅ matchingObject L j := h.conePointUniqueUpToIso (limit.isLimit _)
  have w : matchingMap L j = e.hom := by
    apply limit.hom_ext
    intro k
    rw [matchingMap_π]
    exact (IsLimit.conePointUniqueUpToIso_hom_comp h (limit.isLimit _) k).symm
  rw [w]
  infer_instance

/-- The original sharp mapping end on a continuous tower of cofibrant
marked diagrams has Kan fibrational matching maps. -/
theorem fibration_matchingMap_markedSharpEnd [HasInitial MD] [HasTerminal MD]
    (F : J ⥤ MD) [F.IsWellOrderContinuous]
    (hF : ∀ {i j : J} (h : i ⋖ j), projectiveCofibrations D (F.map (homOfLE h.lt.le)))
    (hc : ∀ j, projectiveCofibrations D (initial.to (F.obj j)))
    (Y : MD) (hY : projectiveFibrations D (terminal.from Y)) (j : J) :
    Fibration (matchingMap (F.op ⋙ markedSharpEndSourceFunctor Y) j) := by
  let L := F.op ⋙ markedSharpEndSourceFunctor Y
  change Fibration (matchingMap L j)
  by_cases hj : IsSuccLimit j
  · let : IsIso (matchingMap L j) := isIso_matchingMap_sharpEnd_of_limit F j hj Y
    infer_instance
  · rcases not_isSuccLimit_iff.1 hj with hmin | hsucc
    · let : IsEmpty (Set.Iio j)ᵒᵖ :=
        ⟨fun a ↦ not_lt_of_ge (hmin a.unop.property.le) a.unop.property⟩
      let t : IsTerminal (matchingObject L j) :=
        (isLimitEquivIsTerminalOfIsEmpty SSet.{u} (J := (Set.Iio j)ᵒᵖ)
          (limit.cone (InverseLimitMatching.restrict L (Set.Iio j)))).1 (limit.isLimit _)
      have hK : (L.obj (op j)).KanComplex :=
        kanComplex_markedSharpDiagramEnd (hc j) Y hY
      exact (isFibrant_iff_of_isTerminal _ t).1 hK
    · obtain ⟨i, hi⟩ : ∃ i, i ⋖ j := by simpa only [IsSuccPrelimit, not_forall, not_not] using hsucc
      let k : Set.Iio j := ⟨i, hi.lt⟩
      let t : IsInitial (op k) := IsInitial.ofUniqueHom (fun x ↦
        (homOfLE (show x.unop ≤ k from le_of_not_gt (fun h ↦ hi.2 h x.unop.property))).op)
        (fun _ _ ↦ Subsingleton.elim _ _)
      let q := limit.π (InverseLimitMatching.restrict L (Set.Iio j)) (op k)
      let : IsIso q := (limit.isLimit _).isIso_π_app_of_isInitial _ t
      have w : matchingMap L j ≫ q = L.map (homOfLE hi.lt.le).op := matchingMap_π L j (op k)
      have hf : Fibration (L.map (homOfLE hi.lt.le).op) :=
        fibration_markedSharpEndPrecomp _ (hF hi) Y hY
      exact (SSet.modelCategoryQuillen.fibration_iff _).2
        ((SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ q).1
          ((SSet.modelCategoryQuillen.fibration_iff _).1 (w.symm ▸ hf)))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

module

public import HigherToposTheory.Chapter3.MarkedSequentialRestrictionTower
public import HigherToposTheory.Chapter3.MarkedSequentialTailLimit
public import HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
import all HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Dg" => MarkedSimplicialPresheafDiagram

local instance (B : SmallSimplicialCategory.{u}) : HasLimitsOfShape ℕᵒᵖ (Dg B) :=
  hasLimitsOfShape_of_markedValues

variable (E : ℕ ⥤ SmallSimplicialCategory.{u}) (F : ∀ n, Dg (E.obj n))
  (p : ∀ n, (restrict (sequentialLabelMap E n)).obj (F (n + 1)) ⟶ F n)

/-- Compare the two exact restricted inverse limits when the tail
comparison of their original diagrams is supplied. -/
def sequentialRestrictedLimitIso (n : ℕ)
    (e : sequentialTail ⋙ sequentialRestrictionTower E F p n ≅
      sequentialRestrictionTower E F p (n + 1) ⋙ restrict (sequentialLabelMap E n)) :
    limit (sequentialRestrictionTower E F p n) ≅
      (restrict (sequentialLabelMap E n)).obj (limit (sequentialRestrictionTower E F p (n + 1))) := by
  let R := restrict (sequentialLabelMap E n)
  let : R.IsRightAdjoint := (extendAdjunction (sequentialLabelMap E n)).isRightAdjoint
  exact sequentialTailLimitIso _ ≪≫ HasLimit.isoOfNatIso e ≪≫ (preservesLimitIso R _).symm

/-- The exact restricted stage limits glue to a marked diagram on the
colimit if the actual restriction-of-tail comparison is supplied. The
global diagram is fibrant and its original restrictions are weakly
equivalent to the original stages. -/
theorem exists_sequentialRestrictionLimitGlues
    {c : Cocone E} (hc : IsColimit c)
    (hE : ∀ n, weakSaturation.{u} bergnerGenerators (sequentialLabelMap E n))
    (e : ∀ n, sequentialTail ⋙ sequentialRestrictionTower E F p n ≅
      sequentialRestrictionTower E F p (n + 1) ⋙ restrict (sequentialLabelMap E n))
    (hp : ∀ n, projectiveTrivialFibrations (E.obj n) (p n))
    [ModelCategory MarkedSSet.{u}]
    (hM : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (M : ∀ n, ModelCategory (Dg (E.obj n)))
    [ModelCategory (Dg c.pt)]
    (hP : fibrations (Dg c.pt) = projectiveFibrations c.pt)
    (hT : ∀ n, letI := M n; trivialFibrations (Dg (E.obj n)) = projectiveTrivialFibrations (E.obj n))
    (hF : ∀ n, letI := M n; fibrations (Dg (E.obj n)) = projectiveFibrations (E.obj n))
    (hX : ∀ n, letI := M n; IsFibrant (F n)) :
    ∃ H : Dg c.pt, IsFibrant H ∧
      ∀ n, ∃ a : (restrict (c.ι.app n)).obj H ⟶ F n, projectiveTrivialFibrations (E.obj n) a := by
  let L (n : ℕ) := limit (sequentialRestrictionTower E F p n)
  let g n := sequentialRestrictedLimitIso E F p n (e n)
  obtain ⟨H, hH⟩ := exists_markedSequentialColimitDesc_of_iso E hc hE L g
  have hq (n : ℕ) : ∃ a : (restrict (c.ι.app n)).obj H ⟶ F n, projectiveTrivialFibrations (E.obj n) a := by
    let := M n
    obtain ⟨a, ha⟩ := projectiveTrivialFibration_sequentialRestrictionLimit E F p n (hT n) hp
    let b := (hH n).some.hom
    refine ⟨b ≫ a, ?_⟩
    exact hT n ▸ (trivialFibrations (Dg (E.obj n))).comp_mem _ _
      ((trivialFibrations (Dg (E.obj n))).of_isIso b) ((hT n).symm ▸ ha)
  refine ⟨H, (isFibrant_projective_iff_values hP hM H).2 fun x ↦ ?_, hq⟩
  let := simplicialCategoryObjects_preservesColimits.{u}
  let eN : ℕ ≌ ULiftHom.{u} (ULift.{u} ℕ) := ULiftHomULiftCategory.equiv ℕ
  let : PreservesColimitsOfShape ℕ simplicialCategoryObjects.{u} :=
    preservesColimitsOfShape_of_equiv eN.symm simplicialCategoryObjects.{u}
  have hcol := isColimitOfPreserves simplicialCategoryObjects hc
  obtain ⟨n, b, rfl⟩ := Types.jointly_surjective_of_isColimit hcol x
  let := M n
  obtain ⟨a, ha⟩ := hq n
  let : IsFibrant (F n) := hX n
  let : Fibration a := (fibration_iff _).2 ((hT n).symm ▸ ha).1
  exact (isFibrant_projective_iff_values (hF n) hM _).1 (isFibrant_of_fibration a) b

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram

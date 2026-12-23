module

public import HigherToposTheory.Chapter3.MarkedSequentialRestrictionProjectionExact
public import HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluingExact
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictionProjectionExact
import all HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluingExact
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Dg" => MarkedSimplicialPresheafDiagram

local instance (B : SmallSimplicialCategory.{u}) : HasLimitsOfShape ℕᵒᵖ (Dg B) :=
  hasLimitsOfShape_of_markedValues

variable (E : ℕ ⥤ SmallSimplicialCategory.{u}) (F : ∀ n, Dg (E.obj n))
  (p : ∀ n, (restrict (sequentialLabelMap E n)).obj (F (n + 1)) ⟶ F n)

/-- The exact marked tail limits glue on the original realized colimit.
Their projections to the supplied diagrams are projective trivial
fibrations, and they obey the original successor equation. -/
private theorem exists_sequentialRestrictionLimitGlues_compatible
    {c : Cocone E} (hc : IsColimit c)
    (hE : ∀ n, weakSaturation.{u} bergnerGenerators (sequentialLabelMap E n))
    (hp : ∀ n, projectiveTrivialFibrations (E.obj n) (p n))
    [ModelCategory MarkedSSet.{u}]
    (hM : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (M : ∀ n, ModelCategory (Dg (E.obj n)))
    [ModelCategory (Dg c.pt)]
    (hP : fibrations (Dg c.pt) = projectiveFibrations c.pt)
    (hT : ∀ n, letI := M n; trivialFibrations (Dg (E.obj n)) = projectiveTrivialFibrations (E.obj n))
    (hF : ∀ n, letI := M n; fibrations (Dg (E.obj n)) = projectiveFibrations (E.obj n))
    (hX : ∀ n, letI := M n; IsFibrant (F n)) :
    ∃ (H : Dg c.pt) (q : ∀ n, (restrict (c.ι.app n)).obj H ⟶ F n),
      IsFibrant H ∧ (∀ n, projectiveTrivialFibrations (E.obj n) (q n)) ∧
      ∀ n, (sequentialColimitRestrictionIso c H n).hom ≫
            (restrict (sequentialLabelMap E n)).map (q (n + 1)) ≫ p n = q n := by
  let L (n : ℕ) := limit (sequentialRestrictionTower E F p n)
  let e (n : ℕ) := sequentialRestrictedLimitIso E F p n (sequentialRestrictionTailIso E F p n)
  obtain ⟨H, f, hf⟩ := exists_markedSequentialColimitDesc_of_iso_compatible c hc hE L e
  let d (n : ℕ) := sequentialRestrictedLimitProjection E F p n
  let q (n : ℕ) := (f n).hom ≫ d n
  have hq (n : ℕ) : projectiveTrivialFibrations (E.obj n) (q n) := by
    let := M n
    exact hT n ▸ (trivialFibrations (Dg (E.obj n))).comp_mem _ _
      ((trivialFibrations (Dg (E.obj n))).of_isIso _)
      ((hT n).symm ▸ sequentialRestrictedLimitProjection_trivial E F p n (hT n) hp)
  have hH : IsFibrant H := by
    apply (isFibrant_projective_iff_values hP hM H).2
    intro x
    let := simplicialCategoryObjects_preservesColimits.{u}
    let eN : ℕ ≌ ULiftHom.{u} (ULift.{u} ℕ) := ULiftHomULiftCategory.equiv ℕ
    let : PreservesColimitsOfShape ℕ simplicialCategoryObjects.{u} :=
      preservesColimitsOfShape_of_equiv eN.symm simplicialCategoryObjects.{u}
    have hcol := isColimitOfPreserves simplicialCategoryObjects hc
    obtain ⟨n, b, rfl⟩ := Types.jointly_surjective_of_isColimit hcol x
    let := M n
    let : IsFibrant (F n) := hX n
    let : Fibration (q n) := (fibration_iff _).2 ((hT n).symm ▸ hq n).1
    exact (isFibrant_projective_iff_values (hF n) hM _).1 (isFibrant_of_fibration (q n)) b
  refine ⟨H, q, hH, hq, fun n ↦ ?_⟩
  let R := restrict (sequentialLabelMap E n)
  let c' := (sequentialColimitRestrictionIso c H n).hom
  let a := (f n).hom
  let b := (f (n + 1)).hom
  have h := sequentialRestrictedLimitProjection_compatible E F p n
  change c' ≫ R.map (b ≫ d (n + 1)) ≫ p n = a ≫ d n
  rw [R.map_comp, Category.assoc, ← Category.assoc c', ← hf n, Category.assoc, h]

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram

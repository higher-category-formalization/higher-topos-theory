module
public import HigherToposTheory.Chapter3.MarkedSequentialUnstraighteningProjectionExact
public import HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSequentialUnstraighteningProjectionExact
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictedLimitGluingExact
import all HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluingExact
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge

section
open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner
universe u
namespace HigherToposTheory
open MarkedSSet MarkedSimplicialPresheafDiagram
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Compatible projective trivial-fibration successors glue on the
realization of the actual countable simplicial attachment. -/
private theorem exists_originalSequentialDiagramProjections
    (M : MarkedOriginalObjectModelData.{u})
    [ModelCategory SmallSimplicialCategory.{u}] [ModelCategory MarkedSSet.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    {E : ℕ ⥤ SSet.{u}} (c : Cocone E) (hc : IsColimit c)
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    (F : ∀ n, MarkedRealizedDiagram (E.obj n))
    (hF : ∀ n, letI := M.projective (coherentRealization.obj (E.obj n)); IsFibrant (F n))
    (p : ∀ n, realizedLocalDiagram (sequentialBaseStep (E := E) n) (F (n + 1)) ⟶ F n)
    (hp : ∀ n, projectiveTrivialFibrations (coherentRealization.obj (E.obj n)) (p n)) :
    letI := M.projective (coherentRealization.obj c.pt)
    ∃ (H : MarkedRealizedDiagram c.pt) (q : ∀ n, realizedLocalDiagram (sequentialBaseLeg c n) H ⟶ F n),
      IsFibrant H ∧ (∀ n, projectiveTrivialFibrations (coherentRealization.obj (E.obj n)) (q n)) ∧
      ∀ n, (originalDiagramPasting (sequentialBaseLeg c (n + 1)) (sequentialBaseStep (E := E) n)
          (sequentialBaseLeg c n) (sequentialBaseStep_comp c n) H).hom ≫
        (realizedRestriction (sequentialBaseStep (E := E) n)).map (q (n + 1)) ≫ p n = q n := by
  let (B : SmallSimplicialCategory.{u}) : ModelCategory (MarkedSimplicialPresheafDiagram B) := M.projective B
  let E' := E ⋙ coherentRealization
  let C := coherentRealization.mapCocone c
  let : coherentRealization.{u}.IsLeftAdjoint := coherentRealizationAdjunction.isLeftAdjoint
  have hC : IsColimit C := isColimitOfPreserves coherentRealization hc
  have hE (n : ℕ) : weakSaturation.{u} bergnerGenerators (sequentialLabelMap E' n) := by
    let i := sequentialBaseStep (E := E) n
    let : Mono i := hmono n
    change weakSaturation.{u} bergnerGenerators (coherentRealization.map i)
    rw [← hBC, ← trivialFibrations_llp, trivialFibrations_eq_generating_rlp hBC]
    exact realization_llp_of_mono i
  obtain ⟨H, q, hH, hq, hExact⟩ := exists_sequentialRestrictionLimitGlues_compatible E'
    F p hC hE hp hMF (fun n ↦ M.projective (E'.obj n))
    (M.projective_fibrations (coherentRealization.obj c.pt))
    (fun n ↦ M.projective_trivialFibrations (E'.obj n)) (fun n ↦ M.projective_fibrations (E'.obj n)) hF
  refine ⟨H, q, hH, hq, fun n ↦ ?_⟩
  have h := hExact n
  change (sequentialColimitRestrictionIso (coherentRealization.mapCocone c) H n).hom ≫
      (realizedRestriction (sequentialBaseStep (E := E) n)).map (q (n + 1)) ≫ p n = q n at h
  exact (congrArg (· ≫ (realizedRestriction (sequentialBaseStep (E := E) n)).map (q (n + 1)) ≫ p n)
    (originalDiagramPasting_realizedSequentialColimit c n H).symm).trans h

end
end HigherToposTheory

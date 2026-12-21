module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.LeftExactLocalizations.UnitConeComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u

namespace HigherToposTheory

private def stageValue (r : Fin 3) (t : Fin 4) : Fin 2 :=
  if 3 ≤ r.val + t.val then 1 else 0

private theorem stageValue_mono :
    ∀ r r' : Fin 3, ∀ t t' : Fin 4, r ≤ r' → t ≤ t' → stageValue r t ≤ stageValue r' t' := by
  decide

/-- The time coordinate switches on at stage 1 for rank 2, stage 2 for
rank 1, and stage 3 for rank 0. -/
noncomputable def cospanStageClock : (Δ[2] : SSet.{u}) ⊗ Δ[3] ⟶ Δ[1] where
  app _ := ↾fun z ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun i ↦ stageValue (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i),
     fun i j hij ↦ stageValue_mono _ _ _ _
      ((stdSimplex.asOrderHom z.1).monotone hij) ((stdSimplex.asOrderHom z.2).monotone hij)⟩)
  naturality {_ _} f := by rfl

/-- The edge from the initial stage to the final stage. -/
abbrev cospanStageLongEdge : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4)


/-- A rank map into the 2-simplex determines a coherent four-stage family
from the original transformation. For the cospan the rank map has values
1, 2, 0 on the left endpoint, center and right endpoint. -/
noncomputable def cospanTransformationStages {K X : SSet.{u}} (rank : K ⟶ Δ[2])
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) : K ⊗ (Δ[3] : SSet.{u}) ⟶ X :=
  lift (fst _ _) ((rank ▷ (Δ[3] : SSet.{u})) ≫ cospanStageClock) ≫ H

/-- Restricting to the long edge recovers the supplied transformation itself. -/
theorem cospanTransformationStages_long {K X : SSet.{u}} (rank : K ⟶ Δ[2])
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    K ◁ cospanStageLongEdge ≫ cospanTransformationStages rank H = H := by
  rw [cospanTransformationStages, ← Category.assoc, ← Category.id_comp H]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    change stageValue (stdSimplex.asOrderHom (rank.app _ z.1) i)
        (stdSimplex.asOrderHom (((cospanStageLongEdge : (Δ[1] : SSet.{u}) ⟶ Δ[3]).app _ z.2)) i) =
      stdSimplex.asOrderHom z.2 i
    have he : (stdSimplex.asOrderHom (cospanStageLongEdge.{u}.app d z.2)) i =
        (if (stdSimplex.asOrderHom z.2 i : Fin 2) = 0 then (0 : Fin 4) else 3) := by
      change (SimplexCategory.δ (1 : Fin 4)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 i)) = _
      generalize stdSimplex.asOrderHom z.2 i = t
      fin_cases t <;> decide
    rw [he]
    have hv : ∀ (a : Fin 3) (b : Fin 2), stageValue a (if b = 0 then 0 else 3) = b := by decide
    exact hv _ _

/-- The source factorization on the actual cospan base. The flipped horn
gives rank 1 to the left endpoint and rank 0 to the right endpoint. -/
noncomputable def localizationCospanStages {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    (Λ[2, 2] : SSet.{u}) ⊗ Δ[3] ⟶ X :=
  cospanTransformationStages (horn22Flip.hom ≫ (horn 2 (2 : Fin 3)).ι)
    ((p ▷ (Δ[1] : SSet.{u})) ≫ η.h)

/-- The long comparison in the four-stage family is exactly the restricted unit. -/
theorem localizationCospanStages_long {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    (Λ[2, 2] : SSet.{u}) ◁ cospanStageLongEdge ≫ localizationCospanStages η p =
      (p ▷ (Δ[1] : SSet.{u})) ≫ η.h :=
  cospanTransformationStages_long _ _

end HigherToposTheory

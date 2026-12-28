module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedRightCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSourceColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter5.CoherentPointedReindexing
import all HigherToposTheory.Chapter5.PointedRefinementReadback

/-! The pointed right cone reads the prescribed apex at the actual
original radial leg. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000

private theorem markedRightCone_apex {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :
    (simplicialUndercategoryHomEquiv (coneMark x) Δ[0]
      (simplicialRightConePoint.app (V x) ≫ markedRightCone x)).val =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (x ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  let P : SSet.{u} := Δ[0]
  let S := V x
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let baseEvaluation : LeanFormalizations.Quasicategories.simplicialJoin P S ⟶ I :=
    (simplicialUndercategoryHomEquiv x S (𝟙 S)).val
  let E := simplicialUndercategoryHomEquiv (coneMark x) (simplicialRightCone (V x))
  let F := (A x).inv ≫ Jn.map (baseEvaluation ×ₘ 𝟙 P)
  have hT : (E (markedRightCone x)).val = F :=
    congrArg Subtype.val (E.apply_symm_apply ⟨F, markedRightCone_left x⟩)
  let j := Jn.map (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInr S P)
  calc
    _ = j ≫ (E (markedRightCone x)).val :=
      simplicialUndercategoryHomEquiv_naturality (coneMark x) (simplicialRightConePoint.app S)
        (markedRightCone x)
    _ = j ≫ F := congrArg (j ≫ ·) hT
    _ = _ := by
      change Jn.map (𝟙 P ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInr S P) ≫
          (A x).inv ≫ Jn.map (baseEvaluation ×ₘ 𝟙 P) = Jn.map (x ×ₘ 𝟙 P)
      have h := (Iso.eq_comp_inv (A x)).2 (simplicialJoinMapInl_comp_associator P S P)
      rw [← Category.assoc, ← h, ← Jn.map_comp, prod_comp, Category.id_comp]
      apply congrArg Jn.map
      exact Prod.ext (simplicialUndercategoryHomEquiv x S (𝟙 _)).property rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
  (v : a.obj.left ⟶ constantCoefficient K.obj)

private theorem markedRightCone_apex_eq_radial :
    simplicialRightConePoint.app (coherentMarkedSlice a) ≫ markedRightCone (SSet.const (originalLiftedStage a)) =
      actualSourceConeRadial a := by
  apply (simplicialUndercategoryHomEquiv (qVertex a) Δ[0]).injective
  apply Subtype.ext
  refine (markedRightCone_apex (SSet.const (originalLiftedStage a))).trans ?_
  rw [actualSourceConeRadial, Equiv.apply_symm_apply]
  rfl

theorem exists_sourcePointedRightCone_at_original_apex :
    ∃ l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v),
      IsColimitDiagram (sourcePointedRightCone K a v l) ∧
      (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]
        (simplicialRightConePoint.app (coherentMarkedSlice a) ≫ sourcePointedRightCone K a v l)).val =
          kanEdgeJoin (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K))
            (sourceApexPoint K a v)) := by
  obtain ⟨l, _, hl⟩ := exists_actualPointedSourceCone K a v
  refine ⟨l, sourcePointedRightCone_colimit K a v l, ?_⟩
  rw [sourcePointedRightCone, ← Category.assoc, markedRightCone_apex_eq_radial]
  exact hl

end
end HigherToposTheory.HoyoisEquivalenceRecognition

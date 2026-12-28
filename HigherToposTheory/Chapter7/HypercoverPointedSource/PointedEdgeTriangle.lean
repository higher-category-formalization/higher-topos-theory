module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedKanVertex
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter2.UndercategoryLeftFibration

/-! Recover the three literal edges of the triangle classified by a
pointed edge in the original Kan nerve. -/

open CategoryTheory Opposite MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

private abbrev pointedNerve := simplicialUndercategory onePointSpaceVertex.{u}

private abbrev pointedJoinedTriangle (e : pointedNerve.{u} _⦋1⦌) :
    (Δ[2] : SSet.{u+1}) ⟶ spaces.{u} :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ (simplicialUndercategoryHomEquiv
    onePointSpaceVertex Δ[1] (SSet.yonedaEquiv.symm e)).val

/-- The free edge of the classified triangle is the actual pointed
edge projected to the original Kan nerve. -/
theorem pointedJoinedTriangle_base (e : pointedNerve.{u} _⦋1⦌) :
    stdSimplex.δ (0 : Fin 3) ≫ pointedJoinedTriangle e =
      SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection onePointSpaceVertex).app (op ⦋1⦌) e) := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u+1} 0 1
  have hδ : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      stdSimplex.δ (0 : Fin 3) := by
    apply congrArg SSet.stdSimplex.map
    decide
  rw [hδ] at h
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialUndercategoryProjection_homEquiv onePointSpaceVertex
    (SSet.yonedaEquiv.symm e)).symm.trans (SSet.yonedaEquiv_symm_comp _ _)

/-- The two faces containing the fixed point are exactly the
pointing edges of the endpoints. -/
theorem pointedJoinedTriangle_point (e : pointedNerve.{u} _⦋1⦌) (i : Fin 2) :
    stdSimplex.δ i.succ ≫ pointedJoinedTriangle e =
      classifiedUnderEdge onePointSpaceVertex (SSet.const (pointedNerve.{u}.δ i e)) := by
  have h := simplicialJoinStdIso_naturality.{u+1} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  have hi' : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  rw [CategoryTheory.Functor.map_id, hi'] at h
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Prod.mkHom (𝟙 (Δ[0] : SSet.{u+1})) (stdSimplex.δ i))
  change j ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom =
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ at h
  have hi : stdSimplex.δ i.succ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ j := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  let e₀ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 0 0
  let e₁ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 0 1
  let f := SSet.yonedaEquiv.symm e
  let join (n : ℕ) (g : (Δ[n] : SSet.{u+1}) ⟶ pointedNerve.{u}) :=
    (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[n] g).val
  have hf : stdSimplex.δ i ≫ f = SSet.const (pointedNerve.{u}.δ i e) :=
    Eq.trans (stdSimplex.δ_comp_yonedaEquiv_symm e i) (SSet.yonedaEquiv_symm_zero _)
  have hn : join 0 (stdSimplex.δ i ≫ f) = j ≫ join 1 f :=
    simplicialUndercategoryHomEquiv_naturality onePointSpaceVertex (stdSimplex.δ i) f
  change stdSimplex.δ i.succ ≫ e₁.inv ≫ join 1 f = e₀.inv ≫ join 0 _
  calc
    _ = (stdSimplex.δ i.succ ≫ e₁.inv) ≫ join 1 f := (Category.assoc _ _ _).symm
    _ = (e₀.inv ≫ j) ≫ join 1 f := congrArg (· ≫ join 1 f) hi
    _ = e₀.inv ≫ join 0 (stdSimplex.δ i ≫ f) :=
      (Category.assoc _ _ _).trans (congrArg (e₀.inv ≫ ·) hn.symm)
    _ = _ := congrArg (fun g => e₀.inv ≫ join 0 g) hf

end
end HigherToposTheory.HoyoisEquivalenceRecognition

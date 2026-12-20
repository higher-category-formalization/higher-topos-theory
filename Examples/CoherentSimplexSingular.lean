module

import HigherToposTheory.Chapter1.CoherentRealization

/-!
# The middle face of a coherent triangle

The singular comparison for HTT Example 2.2.2.5 takes the middle face of the
identity coherent triangle to the enriched functor selecting its long edge.
The adjunction on the same face uses the specified left Kan extension unit.
-/

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

noncomputable section

private abbrev weight := cosimplicialThickening.{2}
private abbrev singular := Presheaf.restrictedULiftYoneda.{0} weight
private abbrev triangle := weight.obj ⦋2⦌
private abbrev middle : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 1
private abbrev middleFace := SSet.stdSimplex.{2}.map middle

private def triangleSimplex : (singular.obj triangle).obj (op ⦋2⦌) := ULift.up (𝟙 triangle)
private def intervalSimplex : (singular.obj (weight.obj ⦋1⦌)).obj (op ⦋1⦌) :=
  ULift.up (𝟙 (weight.obj ⦋1⦌))

example :
    (coherentSimplexSingularIso.hom.app triangle).app (op ⦋1⦌)
      ((singular.obj triangle).map middle.op triangleSimplex) = weight.map middle := by
  have h := ConcreteCategory.congr_hom
    ((coherentSimplexSingularIso.hom.app triangle).naturality middle.op) triangleSimplex
  change _ = (simplicialNerveFunctor.obj triangle).map middle.op
    ((coherentSimplexSingularIso.hom.app triangle).app (op ⦋2⦌) (ULift.up (𝟙 triangle))) at h
  rw [coherentSimplexSingularIso_hom_app] at h
  refine h.trans ?_
  change weight.map middle ≫ 𝟙 triangle = weight.map middle
  exact Category.comp_id _

example :
    (coherentSimplexSingularIso.hom.app triangle).app (op ⦋1⦌)
      ((singular.map (weight.map middle)).app (op ⦋1⦌) intervalSimplex) =
      weight.map middle := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (coherentSimplexSingularIso.hom.naturality (weight.map middle)) (op ⦋1⦌))
    intervalSimplex
  change _ = (simplicialNerveFunctor.map (weight.map middle)).app (op ⦋1⦌)
    ((coherentSimplexSingularIso.hom.app (weight.obj ⦋1⦌)).app (op ⦋1⦌)
      (ULift.up (𝟙 (weight.obj ⦋1⦌)))) at h
  rw [coherentSimplexSingularIso_hom_app] at h
  refine h.trans ?_
  change 𝟙 (weight.obj ⦋1⦌) ≫ weight.map middle = weight.map middle
  exact Category.id_comp _

example :
    (coherentRealizationAdjunction.{2}.unit.app (Δ[2] : SSet.{2})).app (op ⦋1⦌)
      (SSet.yonedaEquiv middleFace) =
      ((uliftYoneda.{2} : SimplexCategory ⥤ SSet.{2}).leftKanExtensionUnit weight).app ⦋1⦌ ≫
        coherentRealization.map middleFace := by
  rw [← coherentRealizationStdSimplexIso_inv]
  have h := coherentRealizationAdjunction_generator
    (𝟙 (coherentRealization.obj (Δ[2] : SSet.{2}))) middleFace
  rw [Adjunction.homEquiv_id] at h
  refine h.trans ?_
  change (coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫
      coherentRealization.map middleFace ≫ 𝟙 _) = _
  exact congrArg (coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ ·) (Category.comp_id _)

example :
    (coherentRealizationAdjunction.{2}.homEquiv (Δ[2] : SSet.{2}) triangle
      (coherentRealizationStdSimplexIso.hom.app ⦋2⦌)).app (op ⦋1⦌)
      (SSet.yonedaEquiv middleFace) = weight.map middle := by
  rw [coherentRealizationAdjunction_generator]
  have h := coherentRealizationStdSimplexIso.{2}.inv.naturality middle
  change weight.map middle ≫ coherentRealizationStdSimplexIso.inv.app ⦋2⦌ =
    coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ coherentRealization.map middleFace at h
  change coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫ coherentRealization.map middleFace ≫
    (coherentRealizationStdSimplexIso.app ⦋2⦌).hom = weight.map middle
  rw [← Category.assoc, ← h, Category.assoc]
  rw [show coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫
      (coherentRealizationStdSimplexIso.app ⦋2⦌).hom = 𝟙 triangle from
    (coherentRealizationStdSimplexIso.app ⦋2⦌).inv_hom_id, Category.comp_id]

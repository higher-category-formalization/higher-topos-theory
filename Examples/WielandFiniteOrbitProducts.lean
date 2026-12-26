module

import HigherToposTheory.Chapter7.WielandFiniteOrbitProducts
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.PresheafLocalizationLimits
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
import HigherToposTheory.Chapter6.ProductDiagramLegs

/-! Evaluation of every sheaf at the actual empty finite action is a final space. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.WielandProfiniteSite
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheoryExamples.WielandFiniteOrbitProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem final_apex_empty_product {A : Type 1} [IsEmpty A]
    (q : simplicialLeftCone (nerve (Discrete A)) ⟶ spaces.{0}) (hq : IsProductDiagram q) :
    IsFinal spaces.{0} (limitConeApex q) := by
  let h₀ : Limits.IsInitial (nerve (Discrete A)) := FiniteLimitCompletion.isInitial_of_isEmpty
    fun n ↦ ⟨fun x ↦ isEmptyElim ((x.obj 0).as)⟩
  let i := initialIsInitial.uniqueUpToIso h₀
  let Q := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ i.hom) ≫ q
  have hQ : IsLimitDiagram Q := (isLimitDiagram_iff_of_iso i q).1 hq
  have h := isFinal_apex_of_empty_limit Q hQ
  change IsFinal _ (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ i.hom) ≫ q)) at h
  rwa [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at h

/-- The actual empty action yields the nullary product of spaces. -/
example (p : ℕ) [Fact p.Prime] (G : (finiteInfinitySheaves p) _⦋0⦌) :
    letI : Fintype (trivialContinuousZpSet p Empty).carrier := inferInstanceAs (Fintype Empty)
    IsFinal spaces.{0} ((finiteSheafEvaluation p ((finiteSiteEquiv p).inverse.obj
      (asFiniteAction p (trivialContinuousZpSet p Empty)))).app (op ⦋0⦌) G) := by
  let : Fintype (trivialContinuousZpSet p Empty).carrier := inferInstanceAs (Fintype Empty)
  let T := asFiniteAction p (trivialContinuousZpSet p Empty)
  let X := (finiteSiteEquiv p).inverse.obj T
  have : IsEmpty (finiteOrbitIndex p X) := by
    refine ⟨fun c ↦ ?_⟩
    induction c using Quotient.inductionOn with
    | h x => exact Empty.elim ((finiteSiteEquiv p).counitIso.hom.app T |>.hom.hom x)
  change IsFinal _ ((finiteSheafEvaluation p X).app _ G)
  rw [← finiteOrbitValueCone_apex]
  exact final_apex_empty_product _ (isProductDiagram_finiteOrbitValueCone p X G)

end
end HigherToposTheoryExamples.WielandFiniteOrbitProducts

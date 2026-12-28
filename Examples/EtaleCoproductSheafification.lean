module

import HigherToposTheory.Chapter7.EtaleCoproductSheafification
import all Examples.ConnectedAffineEtaleBasis

/-! The actual coproduct injections on the original proper chart in the small étale site. -/

open CategoryTheory Limits Opposite

namespace HigherToposTheory.Examples.EtaleCoproductSheafification

open HigherToposTheory.EtaleSchemeComponents HigherToposTheory.SmallEtaleLimitSite
open HigherToposTheory.Examples.ConnectedAffineEtaleBasis

noncomputable section

private def pair : FormalCoproduct (Site base) := ⟨Bool, fun _ ↦ ⊤_ (Site base)⟩

private def chartSection (T : Site base) (i : Bool) :=
  (chartSections pair T).symm ⟨i, terminal.from T⟩

private def afterSheafify (T : Site base) (i : Bool) :
    (inclusion base).obj T ⟶ (realize base).obj pair :=
  (sheafifyCoproductRestriction base pair).hom.app (op T)
    ((toSheafify (topology base) (FormalCoproduct.yoneda.obj pair)).app (op T) (chartSection T i))

set_option backward.isDefEq.respectTransparency false in
private theorem afterSheafify_eq (T : Site base) (i : Bool) :
    afterSheafify T i = (inclusion base).map (terminal.from T) ≫
      Sigma.ι (realizationCharts base pair) i := by
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_coproductRestriction base pair) (op T)) (chartSection T i)).trans
      (coproductRestriction_chart base pair i (terminal.from T))

set_option backward.isDefEq.respectTransparency false in
/-- The connected chart over the proper open `D(2)` retains its two distinct injections
after applying the actual sheafification comparison. -/
theorem movingSheafifiedCoproduct :
    ∃ (A : base.AffineEtale)
      (f : (inclusion base).obj ((affineInclusion base).obj A) ⟶ openObject),
      genericPrime ∈ Set.range (f.left ≫ twoOpen.ι) ∧ primeTwo ∉ Set.range (f.left ≫ twoOpen.ι) ∧
      afterSheafify ((affineInclusion base).obj A) false ≠
        afterSheafify ((affineInclusion base).obj A) true := by
  obtain ⟨A, f, hA, hgen, htwo⟩ := exists_movingConnectedChart
  refine ⟨A, f, hgen, htwo, ?_⟩
  let T := (affineInclusion base).obj A
  let : ConnectedSpace ((inclusion base).obj T).left := hA.2
  let U := realizationCharts base pair
  intro h
  have he : (etaleSummandHomEquiv U) ⟨false, (inclusion base).map (terminal.from T)⟩ =
      (etaleSummandHomEquiv U) ⟨true, (inclusion base).map (terminal.from T)⟩ := by
    rw [etaleSummandHomEquiv_apply, etaleSummandHomEquiv_apply]
    exact (afterSheafify_eq T false).symm.trans (h.trans (afterSheafify_eq T true))
  exact Bool.noConfusion (congrArg Sigma.fst ((etaleSummandHomEquiv U).injective he))

end

end HigherToposTheory.Examples.EtaleCoproductSheafification

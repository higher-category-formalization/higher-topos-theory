module

import all LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import all HigherToposTheory.Chapter7.SpaceColimitComponents

/-! The actual lifted pointed cone preserves its diagram and apex
before evaluation by the compact sphere test. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 145000

private abbrev liftPointedRightCone {D P : SSet.{u}} (c : simplicialRightCone D ⟶ P) :
    simplicialRightCone ((SSet.uliftFunctor.{u+1, u}).obj D) ⟶ (SSet.uliftFunctor.{u+1, u}).obj P :=
  (uliftJoinStdIso.{u,u+1} D ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u+1,u}).map c

/-- The base of the lifted cone is the actual lifted original diagram. -/
theorem liftPointedRightCone_base {D P : SSet.{u}} (c : simplicialRightCone D ⟶ P) :
    colimitConeDiagram (liftPointedRightCone.{u} c) =
      (SSet.uliftFunctor.{u+1,u}).map (colimitConeDiagram c) := by
  let L := SSet.uliftFunctor.{u+1,u}
  let e := uliftJoinStdIso.{u,u+1} D ⦋0⦌
  have h : LeanFormalizations.Quasicategories.simplicialJoinInl (L.obj D) (Δ[0] : SSet.{u+1}) ≫ e.inv =
      L.map (LeanFormalizations.Quasicategories.simplicialJoinInl D (Δ[0] : SSet.{u})) :=
    ((Iso.eq_comp_inv e).2 (uliftJoinStdIso_inl D ⦋0⦌)).symm
  change LeanFormalizations.Quasicategories.simplicialJoinInl (L.obj D) Δ[0] ≫ e.inv ≫ L.map c =
    L.map (LeanFormalizations.Quasicategories.simplicialJoinInl D Δ[0] ≫ c)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map c) h).trans (L.map_comp _ _).symm)

/-- The apex is the same original vertex in the lifted universe. -/
theorem liftPointedRightCone_apex {D P : SSet.{u}} (c : simplicialRightCone D ⟶ P) :
    colimitConeApex (liftPointedRightCone.{u} c) = ULift.up (colimitConeApex c) := by
  let L := SSet.uliftFunctor.{u+1,u}
  let e := uliftJoinStdIso.{u,u+1} D ⦋0⦌
  let j := uliftStdIso.{u,u+1} ⦋0⦌
  let f := LeanFormalizations.Quasicategories.simplicialJoinInr D (Δ[0] : SSet.{u})
  let g := LeanFormalizations.Quasicategories.simplicialJoinInr (L.obj D) (Δ[0] : SSet.{u+1})
  have h : L.map f ≫ e.hom = j.hom ≫ g := by
    change L.map f ≫ (uliftJoinIso D (Δ[0] : SSet.{u})).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (L.obj D) ×ₘ j.hom) = _
    rw [← Category.assoc, uliftJoinIso_inr, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
  have hi : g ≫ e.inv = j.inv ≫ L.map f := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  have hh : g ≫ e.inv ≫ L.map c = j.inv ≫ L.map (f ≫ c) := by
    rw [← Category.assoc, hi, Category.assoc, ← L.map_comp]
  exact congrArg SSet.yonedaEquiv hh

end
end HigherToposTheory.HoyoisEquivalenceRecognition

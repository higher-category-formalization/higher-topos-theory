module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.IdemCofinalApproximation
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# The sequence associated to an idempotent of presheaves

In the small-space-valued presheaf quasicategory on a potentially large
base, the sequence associated to a coherent idempotent has a colimit cone.
Its restriction to each successor edge is the specified idempotent. The
cofinal comparison of HTT Remark 4.4.5.18 gives a colimit of the original
coherent idempotent as well.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

example {C : SSet.{u + 1}}
    (F : (LeanFormalizations.Quasicategories.Idem : SSet.{u + 1}) ⟶ presheavesWith.{u + 1, u + 1} spaces.{u} C) :
    ∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        presheavesWith.{u + 1, u + 1} spaces.{u} C,
      IsColimitDiagram c ∧
      (∀ n : ℕ, (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 (Nat.le_succ n)))) =
          F.app (op ⦋1⦌) (idemChainE 1)) ∧
      ∃ d : simplicialRightCone (LeanFormalizations.Quasicategories.Idem : SSet.{u + 1}) ⟶
          presheavesWith.{u + 1, u + 1} spaces.{u} C,
        simplicialRightConeDiagram.app _ ≫ d = F ∧ IsColimitDiagram d := by
  let q := natToIdemMap.{u + 1} ≫ F
  obtain ⟨c, hc, hcolim⟩ := exists_sequentialColimit_presheavesWith q
  refine ⟨c, hcolim, fun n ↦ ?_, ?_⟩
  · rw [hc]
    exact natToIdemMap_comp_app_edge F (show ULift.up n < ULift.up (n + 1) from Nat.lt_succ_self n)
  · let v := (simplicialUndercategoryVertexEquiv q).symm ⟨c, hc⟩
    have hv : SimplicialMap.IsHInitial v :=
      (isInfinityColimit_iff_isHInitial q v).1 ((isInfinityColimit_iff_isColimitDiagram q v).2
        (by simpa only [v, Equiv.apply_symm_apply] using hcolim))
    let r := simplicialUndercategoryChange (r := q) F natToIdemMap (𝟙 _)
      (by rw [Category.comp_id])
    let G := mapHomotopyCategory r
    let : G.IsEquivalence :=
      (isCategoricalEquivalence_simplicialUndercategoryRestrict_natToIdemMap F).isEquivalence_mapHomotopyCategory
    let w := HomotopyCategory.objEquiv (G.objPreimage (HomotopyCategory.mk v))
    have hw : HomotopyCategory.mk w = G.objPreimage (HomotopyCategory.mk v) :=
      HomotopyCategory.objEquiv.symm_apply_apply _
    have e : HomotopyCategory.mk (r.app (op ⦋0⦌) w) ≅ HomotopyCategory.mk v :=
      eqToIso (congrArg G.obj hw) ≪≫ G.objObjPreimageIso (HomotopyCategory.mk v)
    have hw' := (isHInitial_simplicialUndercategoryRestrict_natToIdemMap_iff F w).2
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hv)
    exact ⟨_, (simplicialUndercategoryVertexEquiv F w).property,
      (isInfinityColimit_iff_isColimitDiagram F w).1 ((isInfinityColimit_iff_isHInitial F w).2 hw')⟩

namespace PresheafSequentialColimitsExamples

/-- Each transition includes the first n elements into the first m elements. -/
private def finiteSets : ULift.{1} ℕ ⥤ Type where
  obj n := Fin n.down
  map f := ↾Fin.castLE (leOfHom f : _)
  map_id _ := rfl
  map_comp _ _ := rfl

private def finiteNerve : nerve (ULift.{1} ℕ) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ finiteSets
  naturality _ _ _ := rfl

private noncomputable def finiteSpaces : nerve (ULift.{1} ℕ) ⟶ spaces.{0} :=
  finiteNerve ≫ discreteSpaces

private noncomputable def finitePresheaves : nerve (ULift.{1} ℕ) ⟶ presheaves (Δ[0] : SSet.{0}) :=
  finiteSpaces ≫ presheaves.pointIso.inv

private theorem finiteSpaces_vertex (n : ℕ) :
    finiteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up n)) = spaces.ofKan (discreteKan (Fin n)) :=
  discreteSpaces_vertex (Fin n)

private theorem finitePresheaves_zero_ne_one :
    finitePresheaves.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 0)) ≠
      finitePresheaves.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 1)) := by
  have he : finitePresheaves ≫ presheaves.pointIso.hom = finiteSpaces := by
    rw [finitePresheaves, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  intro h
  have hn : finiteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 0)) =
      finiteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 1)) := by
    rw [← he]
    exact congrArg (presheaves.pointIso.hom.app (op ⦋0⦌)) h
  rw [finiteSpaces_vertex, finiteSpaces_vertex] at hn
  have hK := congrArg spaces.vertexEquiv hn
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hK
  have hFin : Fin 0 = Fin 1 := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hK
  exact Fin.elim0 (cast hFin.symm 0)

/-- A colimit cone whose original finite presheaves at stages zero and one
are distinct, with a colimit after evaluation on the point. -/
example :
    ∃ c : simplicialRightCone (nerve (ULift.{1} ℕ)) ⟶ presheaves (Δ[0] : SSet.{0}),
      simplicialRightConeDiagram.app _ ≫ c = finitePresheaves ∧ IsColimitDiagram c ∧
      ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 0)) ≠
        (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 1))) ∧
      ∀ s : ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}).op) _⦋0⦌,
        IsColimitDiagram (c ≫ evalAtVertex s spaces.{0}) := by
  obtain ⟨c, hc, hcolim⟩ := exists_sequentialColimit_presheaves finitePresheaves
  let : FunctorToTypes.Small.{0} (nerve (ULift.{1} ℕ)) := small_nerve_uliftNat
  exact ⟨c, hc, hcolim, hc.symm ▸ finitePresheaves_zero_ne_one,
    (isColimitDiagram_functorSpaces_iff c).1 hcolim⟩

end PresheafSequentialColimitsExamples

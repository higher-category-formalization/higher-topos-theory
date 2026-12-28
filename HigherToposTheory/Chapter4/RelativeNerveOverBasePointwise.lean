module

public import HigherToposTheory.Chapter4.RelativeNerveOverBaseReindexing
import all HigherToposTheory.Chapter3.RelativeNerve

/-! The projection of the actual relative nerve of a pointwise left-fibrant
strict diagram is a left fibration over the product of its site and nerve. -/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem terminalEvaluation_comp_relativeNerveBaseMap
    {C : SSet.{u}} {D : Type u} [SmallCategory D] (F : D ⥤ Over C)
    {t : D} (ht : IsTerminal t) :
    terminalEvaluation (F ⋙ Over.forget C) ht ≫ (F.obj t).hom = relativeNerveBaseMap F := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨⟨k⟩⟩ := n
  rw [NatTrans.comp_app_apply]
  change (F.obj t).hom.app _ (SSet.yonedaEquiv (z.terminalValue ht)) = _
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv ((z.value (Fin.last k) ≫ (F.map (ht.from _)).left) ≫ (F.obj t).hom) = _
  rw [Category.assoc, Over.w]
  exact (relativeNerveCoconeMap_app (overStructureMap F) z).symm

set_option backward.isDefEq.respectTransparency false in
/-- The relative nerve of a strict diagram of left fibrations over one site
is a left fibration over the product of that site and its actual indexing nerve. -/
theorem leftFibrations_relativeNerveOverProjection_of_pointwise
    {C : SSet.{u}} {D : Type u} [SmallCategory D] (F : D ⥤ Over C)
    (hF : ∀ d, leftFibrations (F.obj d).hom) :
    leftFibrations (relativeNerveOverProjection F) := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let j := (horn (n + 1) i).ι
  let bI := b ≫ snd C (nerve D)
  let bC := b ≫ fst C (nerve D)
  let Q := liftOrdinalChain bI
  let t := terminalOrdinalVertex.{u} (n + 1)
  let ht := terminalOrdinalVertex_isTerminal.{u} (n + 1)
  let e := (stdSimplex.isoNerve.{u} (n + 1)).hom
  let P := isPullback_relativeNerveReindex Q (F ⋙ Over.forget C)
  let z := j ≫ e
  have hIndex : a ≫ relativeNerveProjection (F ⋙ Over.forget C) = z ≫ nerveMap Q := by
    have h := sq.w =≫ snd C (nerve D)
    rw [relativeNerveOverProjection, Category.assoc, lift_snd, Category.assoc] at h
    rw [h, Category.assoc, liftOrdinalChain_nerve bI]
  let a' := P.lift a z hIndex
  have hSite : relativeNerveReindex Q (F ⋙ Over.forget C) ≫ relativeNerveBaseMap F =
      relativeNerveBaseMap (Q ⋙ F) := by
    have h := (isPullback_relativeNerveOverReindex Q F).w =≫ fst C (nerve D)
    simpa only [Category.assoc, relativeNerveOverProjection, lift_fst, whiskerLeft_fst] using h
  let ev := terminalEvaluation (Q ⋙ F ⋙ Over.forget C) ht
  have hEv : ev ≫ ((Q ⋙ F).obj t).hom = relativeNerveBaseMap (Q ⋙ F) :=
    terminalEvaluation_comp_relativeNerveBaseMap (Q ⋙ F) ht
  have sqC : CommSq (a' ≫ ev) j ((Q ⋙ F).obj t).hom bC := ⟨by
    rw [Category.assoc, hEv, ← hSite, ← Category.assoc, P.lift_fst]
    have h := sq.w =≫ fst C (nerve D)
    simpa only [Category.assoc, relativeNerveOverProjection, lift_fst] using h⟩
  obtain ⟨v⟩ := ((hF (Q.obj t)) _ (leftHornInclusions.intro i hi)).sq_hasLift sqC |>.exists_lift
  have sqI : CommSq a' j (relativeNerveProjection (Q ⋙ F ⋙ Over.forget C)) e :=
    ⟨P.lift_snd _ _ _⟩
  have htLast : (SSet.yonedaEquiv e).obj (Fin.last (n + 1)) = t := rfl
  obtain ⟨w, hw⟩ := exists_lift_horn_terminal hi ht htLast sqI v.l v.fac_left.symm
  refine CommSq.HasLift.mk' ⟨w.l ≫ relativeNerveReindex Q (F ⋙ Over.forget C), ?_, ?_⟩
  · rw [← Category.assoc, w.fac_left, P.lift_fst]
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, relativeNerveOverProjection, lift_fst]
      rw [hSite, ← hEv, ← Category.assoc, hw]
      exact v.fac_right
    · simp only [Category.assoc, relativeNerveOverProjection, lift_snd]
      rw [P.w, ← Category.assoc, w.fac_right, liftOrdinalChain_nerve bI]

end
end HigherToposTheory

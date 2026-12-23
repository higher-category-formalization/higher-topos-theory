module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarRelativeFactorization

variable {B D : SmallSimplicialCategory.{u}} {i : B ⟶ D} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}

local notation "C" => MarkedBarRelativeFactorization i F x d v

private abbrev relabel {b c : B} (g : (b ⟶[SSet.{u}] c).obj d) :=
  (i.map b c).app d g

variable {a c : MarkedBarRelativeFactorization i F x d v}

/-- Factorizing an original label arrow specifies the only possible
intermediate bar factorization. Its connector is obtained by the prefix
and its coefficient by the suffix. -/
def splitObject (f : Hom a c) (b : B)
    (g : (a.label ⟶[SSet.{u}] b).obj d) (h : (b ⟶[SSet.{u}] c.label).obj d)
    (w : barLabelComp g h = f.val) : C where
  label := b
  connector := barLabelComp a.connector (relabel g)
  coefficient := barValueAct F (relabel h) c.coefficient
  augmentation := by
    have hw : barLabelComp (relabel g) (relabel h) = relabel (f.val) :=
      ((degreeFunctor i d).map_comp g h).symm.trans (congrArg (fun t ↦ (i.map a.label c.label).app d t) w)
    rw [MarkedBarEvaluationFiber.barAct_comp, ← MarkedBarEvaluationFiber.barAct_comp (relabel g) (relabel h),
      hw, f.property.2]
    exact a.augmentation

/-- The initial part of the lifted subdivision has the original prefix
as its arrow in the smaller label. -/
def splitLeft (f : Hom a c) (b : B)
    (g : (a.label ⟶[SSet.{u}] b).obj d) (h : (b ⟶[SSet.{u}] c.label).obj d)
    (w : barLabelComp g h = f.val) : a ⟶ splitObject f b g h w := by
  change Hom a (splitObject f b g h w)
  refine ⟨g, rfl, ?_⟩
  have hw : barLabelComp (relabel g) (relabel h) = relabel (f.val) :=
    ((degreeFunctor i d).map_comp g h).symm.trans (congrArg (fun t ↦ (i.map a.label c.label).app d t) w)
  change barValueAct F (relabel g) (barValueAct F (relabel h) c.coefficient) = a.coefficient
  rw [← MarkedBarEvaluationFiber.barAct_comp, hw]
  exact f.property.2

/-- The final part of the lifted subdivision has the original suffix
as its arrow in the smaller label. -/
def splitRight (f : Hom a c) (b : B)
    (g : (a.label ⟶[SSet.{u}] b).obj d) (h : (b ⟶[SSet.{u}] c.label).obj d)
    (w : barLabelComp g h = f.val) : splitObject f b g h w ⟶ c := by
  change Hom (splitObject f b g h w) c
  refine ⟨h, ?_, rfl⟩
  have hw : barLabelComp (relabel g) (relabel h) = relabel (f.val) :=
    ((degreeFunctor i d).map_comp g h).symm.trans (congrArg (fun t ↦ (i.map a.label c.label).app d t) w)
  change barLabelComp (barLabelComp a.connector (relabel g)) (relabel h) = c.connector
  exact (@Category.assoc D (homCategoryAtDegree D d) x (i.obj a.label) (i.obj b)
    (i.obj c.label) a.connector (relabel g) (relabel h)).trans
      ((congrArg (barLabelComp a.connector) hw).trans f.property.1)

/-- Subdivision of an actual bar factorization arrow composes back to
that exact arrow. -/
theorem splitLeft_comp_splitRight (f : Hom a c) (b : B)
    (g : (a.label ⟶[SSet.{u}] b).obj d) (h : (b ⟶[SSet.{u}] c.label).obj d)
    (w : barLabelComp g h = f.val) :
    splitLeft f b g h w ≫ splitRight f b g h w = f :=
  Subtype.ext w

/-- Any other pair of arrows with the same original labels has the
same intermediate factorization. -/
theorem splitObject_unique (f : Hom a c) (b : B)
    (g : (a.label ⟶[SSet.{u}] b).obj d) (h : (b ⟶[SSet.{u}] c.label).obj d)
    (w : barLabelComp g h = f.val)
    {e : C} (hb : e.label = b)
    (α : a ⟶ e) (β : e ⟶ c) (hα : HEq (show Hom a e from α).val g) (hβ : HEq (show Hom e c from β).val h) :
    e = splitObject f b g h w := by
  subst b
  have hα' := eq_of_heq hα
  have hβ' := eq_of_heq hβ
  have h₁ := (show Hom a e from α).property.1
  have h₂ := (show Hom e c from β).property.2
  rw [hα'] at h₁
  rw [hβ'] at h₂
  exact MarkedBarRelativeFactorization.ext rfl (heq_of_eq h₁.symm) (heq_of_eq h₂.symm)

/-- In vertical degree one, acting by the suffix on a marked final edge
produces a marked intermediate edge of the original coefficient diagram. -/
theorem coefficient_suffix_mem {v₁ : (F.diagram.presheaf.value x).obj (op ⦋1⦌)}
    {c : MarkedBarRelativeFactorization i F x (op ⦋1⦌) v₁}
    {b : B} (h : (b ⟶[SSet.{u}] c.label).obj (op ⦋1⦌))
    (hc : SSet.yonedaEquiv.symm c.coefficient ∈ F.marked (i.obj c.label)) :
    SSet.yonedaEquiv.symm (barValueAct F ((i.map b c.label).app (op ⦋1⦌) h) c.coefficient) ∈
      F.marked (i.obj b) := by
  let t := (i.map b c.label).app (op ⦋1⦌) h
  let e : (Δ[1] : SSet.{u}) ⟶ (i.obj b ⟶[SSet.{u}] i.obj c.label) := SSet.yonedaEquiv.symm t
  let a : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value (i.obj c.label) :=
    SSet.yonedaEquiv.symm c.coefficient
  have hm := F.action_mem e hc
  have ht : SSet.yonedaEquiv (F.diagram.presheaf.translateSimplex e a) = barValueAct F t c.coefficient := by
    rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
    change (F.diagram.presheaf.action (i.obj b) (i.obj c.label)).app (op ⦋1⦌)
      (SSet.yonedaEquiv e, SSet.yonedaEquiv a) = _
    rw [show SSet.yonedaEquiv e = t from Equiv.apply_symm_apply _ _,
      show SSet.yonedaEquiv a = c.coefficient from Equiv.apply_symm_apply _ _]
  rwa [← ht, Equiv.symm_apply_apply]

end MarkedBarRelativeFactorization

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram

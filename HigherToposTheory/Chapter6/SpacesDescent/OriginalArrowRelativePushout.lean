module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelApex
public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSpan
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSpan
import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter4.RelativeNerveComparison
import Mathlib.CategoryTheory.Limits.Comma

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local instance originalArrowRelativePushoutKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- The arrow on the two relative nerves of an ordinary diagram of arrows. -/
@[expose] def relativeNerveArrow (F : C ⥤ Arrow SSet.{u}) : Arrow SSet.{u} :=
  Arrow.mk (relativeNerveMap (Functor.whiskerLeft F Arrow.leftToRight))

/-- The strict fibre of the relative nerve arrow at a vertex. -/
@[expose] def relativeNerveArrowFiber (F : C ⥤ Arrow SSet.{u}) (x : C) :
    F.obj x ⟶ relativeNerveArrow F :=
  Arrow.homMk (relativeNerveFiberInclusion (F ⋙ Arrow.leftFunc) x)
    (relativeNerveFiberInclusion (F ⋙ Arrow.rightFunc) x) (by
      ext d v
      let η := Functor.whiskerLeft F Arrow.leftToRight
      let k := constantBaseSimplex (F ⋙ Arrow.leftFunc) x d.unop v
      change (⟨k.base, (fun j ↦ k.value j ≫ η.app (k.base.obj j)), _⟩ :
          RelativeNerve.Simplex (F ⋙ Arrow.rightFunc) d.unop.len) =
        constantBaseSimplex (F ⋙ Arrow.rightFunc) x d.unop ((F.obj x).hom.app d v)
      refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
      change (_ ≫ SSet.yonedaEquiv.symm v) ≫ (F.obj x).hom =
        _ ≫ SSet.yonedaEquiv.symm ((F.obj x).hom.app d v)
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp])

/-- Inclusion of a relative nerve arrow over a reindexed base. -/
@[expose] def relativeNerveArrowReindex (G : D ⥤ C) (F : C ⥤ Arrow SSet.{u}) :
    relativeNerveArrow (G ⋙ F) ⟶ relativeNerveArrow F :=
  Arrow.homMk (relativeNerveReindex G (F ⋙ Arrow.leftFunc))
    (relativeNerveReindex G (F ⋙ Arrow.rightFunc)) (by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro v
      rfl)

/-- Evaluate an arrow of relative nerves at a terminal indexing vertex. -/
@[expose] def relativeNerveArrowTerminal (F : C ⥤ Arrow SSet.{u}) {t : C} (ht : IsTerminal t) :
    relativeNerveArrow F ⟶ F.obj t :=
  Arrow.homMk (terminalEvaluation (F ⋙ Arrow.leftFunc) ht)
    (terminalEvaluation (F ⋙ Arrow.rightFunc) ht) (by
      ext d v
      rcases d with ⟨⟨n⟩⟩
      let x : RelativeNerve.Simplex (F ⋙ Arrow.leftFunc) n := v
      change (F.obj t).hom.app (op ⦋n⦌) (SSet.yonedaEquiv (x.terminalValue ht)) =
        SSet.yonedaEquiv (x.value (Fin.last n) ≫
          (F.obj (x.base.obj (Fin.last n))).hom ≫ (F.map (ht.from _)).right)
      rw [← SSet.yonedaEquiv_comp]
      exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (x.value (Fin.last n) ≫ ·) (Arrow.w _))))

/-- The actual cocone maps on the two relative nerves form an arrow morphism. -/
@[expose] def relativeNerveArrowCocone {F : C ⥤ Arrow SSet.{u}} (c : Cocone F) :
    relativeNerveArrow F ⟶ c.pt :=
  Arrow.homMk (relativeNerveCoconeMap (Arrow.leftFunc.mapCocone c).ι)
    (relativeNerveCoconeMap (Arrow.rightFunc.mapCocone c).ι) (by
      ext d v
      rcases d with ⟨⟨n⟩⟩
      let x : RelativeNerve.Simplex (F ⋙ Arrow.leftFunc) n := v
      change c.pt.hom.app (op ⦋n⦌)
        (SSet.yonedaEquiv (x.value (Fin.last n) ≫ (c.ι.app x.base.right).left)) =
        SSet.yonedaEquiv (x.value (Fin.last n) ≫ (F.obj x.base.right).hom ≫ (c.ι.app x.base.right).right)
      rw [← SSet.yonedaEquiv_comp]
      exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (x.value (Fin.last n) ≫ ·) (Arrow.w _))))

theorem relativeNerveArrowFiber_terminal (F : C ⥤ Arrow SSet.{u}) {t : C}
    (ht : IsTerminal t) (a : C) :
    relativeNerveArrowFiber F a ≫ relativeNerveArrowTerminal F ht = F.map (ht.from a) := by
  apply Arrow.hom_ext
  · exact fiberInclusion_comp_terminalEvaluation (F ⋙ Arrow.leftFunc) ht a
  · exact fiberInclusion_comp_terminalEvaluation (F ⋙ Arrow.rightFunc) ht a

theorem relativeNerveArrowReindex_cocone {F : C ⥤ Arrow SSet.{u}} (c : Cocone F) (G : D ⥤ C)
    {t : D} (ht : IsTerminal t) :
    relativeNerveArrowReindex G F ≫ relativeNerveArrowCocone c =
      relativeNerveArrowTerminal (G ⋙ F) ht ≫ c.ι.app (G.obj t) := by
  apply Arrow.hom_ext
  · exact reindex_comp_coconeMap (Arrow.leftFunc.mapCocone c) G ht
  · exact reindex_comp_coconeMap (Arrow.rightFunc.mapCocone c) G ht

private def fiberLeg₁ (F : SpanPoset.{u} ⥤ Arrow SSet.{u}) :
    F.obj kanSpanRoot ⟶ relativeNerveArrow (leg₁ ⋙ F) := relativeNerveArrowFiber (leg₁ ⋙ F) (ULift.up (0 : Fin 2))

private def fiberLeg₂ (F : SpanPoset.{u} ⥤ Arrow SSet.{u}) :
    F.obj kanSpanRoot ⟶ relativeNerveArrow (leg₂ ⋙ F) := relativeNerveArrowFiber (leg₂ ⋙ F) (ULift.up (0 : Fin 2))

/-- The ordinary pushout of the two relative nerves over the span edges is
the relative nerve arrow over the whole span. -/
private theorem relativeNerveArrow_isPushout (F : SpanPoset.{u} ⥤ Arrow SSet.{u}) :
    IsPushout (fiberLeg₁ F) (fiberLeg₂ F)
      (relativeNerveArrowReindex leg₁ F) (relativeNerveArrowReindex leg₂ F) := by
  have h₁ := spanRelativeNervePushout (F ⋙ Arrow.leftFunc)
  have h₂ := spanRelativeNervePushout (F ⋙ Arrow.rightFunc)
  have w : fiberLeg₁ F ≫ relativeNerveArrowReindex leg₁ F =
      fiberLeg₂ F ≫ relativeNerveArrowReindex leg₂ F := Arrow.hom_ext _ _ h₁.w h₂.w
  let c : PushoutCocone (fiberLeg₁ F) (fiberLeg₂ F) :=
    PushoutCocone.mk (relativeNerveArrowReindex leg₁ F) (relativeNerveArrowReindex leg₂ F) w
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  change IsColimit (C := Comma (𝟭 SSet.{u}) (𝟭 SSet.{u})) c
  apply Comma.fstSndJointlyReflectColimit
  · change IsColimit (Arrow.leftFunc.mapCocone c)
    exact (PushoutCocone.isColimitMapCoconeEquiv c Arrow.leftFunc).symm h₁.isColimit
  · change IsColimit (Arrow.rightFunc.mapCocone c)
    exact (PushoutCocone.isColimitMapCoconeEquiv c Arrow.rightFunc).symm h₂.isColimit

/-- The relative-nerve pushout models a supplied Kan-arrow span cocone
whenever the two cocone maps from the relative nerves are weak equivalences.
Neither leg of the supplied span needs to be monomorphic. -/
theorem kanHomotopyCartesian_of_relativeNerveArrowCocone
    (proper : IsRightProper SSet.{u}) {F : SpanPoset.{u} ⥤ Arrow SSet.{u}}
    (c : Cocone F) (hL : ∀ x, (F.obj x).left.KanComplex) (hR : ∀ x, (F.obj x).right.KanComplex)
    (f₁ : kanSpanRoot ⟶ kanSpanLeft) (f₂ : kanSpanRoot ⟶ kanSpanRight)
    (hA : WeakEquivalence (relativeNerveArrowCocone c).left)
    (hB : WeakEquivalence (relativeNerveArrowCocone c).right)
    (hi : IsKanHomotopyCartesian (F.map f₁)) (hj : IsKanHomotopyCartesian (F.map f₂)) :
    IsKanHomotopyCartesian (c.ι.app kanSpanLeft) ∧ IsKanHomotopyCartesian (c.ι.app kanSpanRight) := by
  let e₁ := relativeNerveArrowTerminal (leg₁ ⋙ F) edgeTerminal
  let e₂ := relativeNerveArrowTerminal (leg₂ ⋙ F) edgeTerminal
  have w₁ : fiberLeg₁ F ≫ e₁ = F.map f₁ := by
    have h := relativeNerveArrowFiber_terminal (leg₁ ⋙ F) edgeTerminal ⟨0⟩
    exact h.trans (congrArg F.map (Subsingleton.elim _ _))
  have w₂ : fiberLeg₂ F ≫ e₂ = F.map f₂ := by
    have h := relativeNerveArrowFiber_terminal (leg₂ ⋙ F) edgeTerminal ⟨0⟩
    exact h.trans (congrArg F.map (Subsingleton.elim _ _))
  let : WeakEquivalence e₁.left := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation _ (fun x ↦ hL _) _)
  let : WeakEquivalence e₁.right := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation _ (fun x ↦ hR _) _)
  let : WeakEquivalence e₂.left := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation _ (fun x ↦ hL _) _)
  let : WeakEquivalence e₂.right := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation _ (fun x ↦ hR _) _)
  let : Mono (SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2) : EdgeIndex.{u})) :
      (Δ[0] : SSet.{u}) ⟶ nerve EdgeIndex.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono (fiberLeg₂ F).left :=
    (isPullback_relativeNerveFiber (leg₂ ⋙ F ⋙ Arrow.leftFunc) (ULift.up (0 : Fin 2))).mono_fst_of_mono
  let : Mono (fiberLeg₂ F).right :=
    (isPullback_relativeNerveFiber (leg₂ ⋙ F ⋙ Arrow.rightFunc) (ULift.up (0 : Fin 2))).mono_fst_of_mono
  obtain ⟨h₁, h₂, _⟩ := kanHomotopyCartesian_pushout (relativeNerveArrow_isPushout F)
    ((isKanHomotopyCartesian_iff_postcomp_weakEquivalence proper _ e₁).2 (w₁.symm ▸ hi))
    ((isKanHomotopyCartesian_iff_postcomp_weakEquivalence proper _ e₂).2 (w₂.symm ▸ hj))
  let k := relativeNerveArrowCocone c
  let : WeakEquivalence k.left := hA
  let : WeakEquivalence k.right := hB
  have h₁' := (isKanHomotopyCartesian_iff_postcomp_weakEquivalence proper _ k).1 h₁
  have h₂' := (isKanHomotopyCartesian_iff_postcomp_weakEquivalence proper _ k).1 h₂
  exact ⟨(isKanHomotopyCartesian_iff_precomp_weakEquivalence proper e₁ _).2
    (relativeNerveArrowReindex_cocone c leg₁ edgeTerminal ▸ h₁'),
    (isKanHomotopyCartesian_iff_precomp_weakEquivalence proper e₂ _).2
    (relativeNerveArrowReindex_cocone c leg₂ edgeTerminal ▸ h₂')⟩

end
end HigherToposTheory

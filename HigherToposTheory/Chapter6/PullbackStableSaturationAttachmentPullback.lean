module

public import HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentComposite
import all HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentComposite
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter4.Cofinality
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Pullbacks of the actual attachment tower

The interval from the first stage to the terminal stage is right anodyne
when these stages are distinct. A Cartesian lift extending the entire
supplied pullback square therefore retains that square on the original
interval. On every earlier interval its two rows are the corresponding
edges of the source and original diagrams. Universal colimits give the
source cocones on the same ordinal charts.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PullbackStableSaturation

open ContinuousOrdinalDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {J : Type u} [LinearOrder J] [OrderBot J] [OrderTop J]


/-- A regular attachment order has distinct first and terminal stages. -/
theorem regularAttachmentStages_bot_lt_top {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    letI := regularAttachmentBot.{u,w} κ
    (⊥ : RegularAttachmentStages.{u,w} κ) < ⊤ := by
  let := regularAttachmentBot.{u,w} κ
  have h : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType (ne_of_gt
    (Cardinal.aleph0_pos.trans_le hκ.aleph0_le))
  obtain ⟨j⟩ := h
  exact bot_le.trans_lt (WithTop.coe_lt_top (ULift.up j))

private def extremeStage : Fin 2 →o Set.Iic (⊤ : J) where
  toFun i := ⟨if i = 0 then ⊥ else ⊤, le_top⟩
  monotone' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact bot_le
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h).elim
    · exact le_rfl

private def extremeStageFunctor : ULift.{u} (Fin 2) ⥤ Set.Iic (⊤ : J) :=
  (show Monotone (fun i : ULift.{u} (Fin 2) ↦ (extremeStage (J := J)) i.down) from
    by
      intro i j h
      change i.down ≤ j.down at h
      exact extremeStage.monotone h).functor

private theorem extremeStageFunctor_injective (h : (⊥ : J) < ⊤) :
    Function.Injective (extremeStageFunctor (J := J)).obj := by
  rintro ⟨i⟩ ⟨j⟩ e
  apply ULift.ext
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h.ne (congrArg Subtype.val e)).elim
  · exact (h.ne (congrArg Subtype.val e).symm).elim
  · rfl

private theorem stagePath_eq_nerveMap :
    stagePath (⊤ : J) =
      (stdSimplex.isoNerve 1).hom ≫ nerveMap (extremeStageFunctor (J := J)) := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · rfl
  · rfl
  · exact Subsingleton.elim _ _

private theorem isRightAnodyne_stagePath (h : (⊥ : J) < ⊤) :
    IsRightAnodyne (stagePath (⊤ : J)) := by
  let F := extremeStageFunctor (J := J)
  let : Mono (nerveMap F) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro s t he
    exact CategoryTheory.Functor.ext
      (fun i ↦ extremeStageFunctor_injective h (CategoryTheory.Functor.congr_obj he i))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hF : IsRightAnodyne (nerveMap F) := by
    rw [← isCofinal_iff_isRightAnodyne_of_mono, isCofinal_nerveMap_iff]
    intro x
    let z : StructuredArrow x F := StructuredArrow.mk (Y := ULift.up 1) (homOfLE (show x ≤ F.obj ⟨1⟩ from x.property))
    have hZ : IsTerminal z := IsTerminal.ofUniqueHom
      (fun y ↦ StructuredArrow.homMk (homOfLE (ULift.up_le.2 (Fin.le_last y.right.down)))
        (Subsingleton.elim _ _))
      (fun _ _ ↦ by ext; exact Subsingleton.elim _ _)
    exact isWeaklyContractible_nerve_of_isTerminal hZ
  rw [stagePath_eq_nerveMap]
  intro X Y p hp
  have : HasLiftingProperty (nerveMap F) p := hF p hp
  infer_instance


omit [OrderTop J] in
private theorem isIso_stagePoint_bot : IsIso (stagePoint (⊥ : J)) := by
  let A := Set.Iic (⊥ : J)
  let b : nerve A ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  refine ⟨⟨b, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change ((b ≫ stagePoint (⊥ : J)).app d a : ComposableArrows A d.unop.len) = a
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  exact Subtype.ext (le_antisymm ((b ≫ stagePoint (⊥ : J)).app d a |>.obj i).property bot_le
    |>.trans (le_antisymm (a.obj i).property bot_le).symm)

variable [SuccOrder J]
variable {C : SSet.{u}} {I : Type u} {x : C _⦋0⦌}
variable {s : I → ((Δ[1] : SSet.{u}) ⟶ C)}
variable (D : LocalAttachmentTower.{u,w} (J := J) s x)
variable (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)

/-- A Cartesian lift of the actual tower whose restriction to its entire
first-to-terminal interval is the supplied pullback square. -/
structure LocalAttachmentTower.CartesianPullback [C.Quasicategory] where
  diagram : nerve (Set.Iic (⊤ : J)) ⟶ (ihom (Δ[1] : SSet.{u})).obj C
  cartesian : IsCartesianTransformation diagram
  target : diagram ≫ arrowEndpoint C 1 = D.diagram
  terminal : stagePath (⊤ : J) ≫ diagram = arrowTranspose F

omit [SuccOrder J] in
/-- A Cartesian lift of an ordinal diagram extends the supplied square on
the entire first-to-terminal interval. This applies to an inner attachment
round as well as the outer tower. -/
theorem exists_cartesianPullbackOfOrdinalDiagram [C.Quasicategory]
    (d : nerve (Set.Iic (⊤ : J)) ⟶ C)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C)
    (hStages : (⊥ : J) < ⊤) (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hFD : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = stagePath (⊤ : J) ≫ d) :
    ∃ a : nerve (Set.Iic (⊤ : J)) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation a ∧ a ≫ arrowEndpoint C 1 = d ∧
        stagePath (⊤ : J) ≫ a = arrowTranspose F := by
  let p := arrowEndpoint C 1
  have hCart : IsCartesianTransformation (arrowTranspose F) := by
    apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro e
    rcases stdSimplex_one_edge_cases e with he | rfl
    · exact hp.isCartesianEdge_comp_of_apply_eq e he _
    · rw [Category.id_comp]
      exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
        ((isLimitDiagram_arrowCoherentSquare_transpose _).2 hF)
  have hEdge : arrowTranspose F ≫ p = stagePath (⊤ : J) ≫ d := by
    rw [← arrowAt_transpose (arrowTranspose F) 1, arrowTranspose_involutive, hFD]
  have hi : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map (stagePath (⊤ : J))) :=
    MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_stagePath hStages))
  have hLift := MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hi
  let a : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⟶ MarkedSSet.natural p hp :=
    ⟨arrowTranspose F, fun {e} _ ↦ (isCartesianTransformation_iff_cartesianEdges _).1 hCart e⟩
  let sq : CommSq a (MarkedSSet.sharp.map (stagePath (⊤ : J))) (MarkedSSet.naturalHom p hp)
      (MarkedSSet.sharp.map d) := ⟨MarkedSSet.hom_ext hEdge⟩
  let L := sq.lift
  exact ⟨L.hom, (isCartesianTransformation_iff_cartesianEdges _).2 (fun e ↦ L.map_mem (e := e) trivial),
    congrArg MarkedSSet.Hom.hom sq.fac_right, congrArg MarkedSSet.Hom.hom sq.fac_left⟩

/-- A supplied pullback of the terminal edge lifts to the entire original
tower. The prescribed square is retained literally on the terminal edge. -/
theorem LocalAttachmentTower.exists_cartesianPullback [C.Quasicategory]
    (hStages : (⊥ : J) < ⊤) (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hF : IsLimitDiagram (arrowCoherentSquare F)) (hFD : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = D.terminalEdge) :
    Nonempty (D.CartesianPullback F) := by
  obtain ⟨a, ha, hab, hac⟩ := exists_cartesianPullbackOfOrdinalDiagram D.diagram F hStages hp hF hFD
  exact ⟨⟨a, ha, hab, hac⟩⟩

namespace LocalAttachmentTower.CartesianPullback

variable [C.Quasicategory] {D F}

variable (T : D.CartesianPullback F)

/-- The source diagram of the lifted actual tower. -/
def source : nerve (Set.Iic (⊤ : J)) ⟶ C :=
  T.diagram ≫ arrowEndpoint C 0

/-- The pullback square on a given edge of the original tower. -/
def square (e : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic (⊤ : J))) :
    (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C :=
  arrowTranspose (e ≫ T.diagram)

theorem square_isPullback (e : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic (⊤ : J))) :
    IsLimitDiagram (arrowCoherentSquare (T.square e)) := by
  exact (isLimitDiagram_arrowCoherentSquare_transpose _).2
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
      ((isCartesianTransformation_iff_cartesianEdges _).1 T.cartesian e))

theorem square_source (e : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic (⊤ : J))) :
    arrowAt (T.square e) (stdSimplex.obj₀Equiv.symm 0) = e ≫ T.source := by
  rw [square, arrowAt_transpose, Category.assoc]
  rfl

theorem square_target (e : (Δ[1] : SSet.{u}) ⟶ nerve (Set.Iic (⊤ : J))) :
    arrowAt (T.square e) (stdSimplex.obj₀Equiv.symm 1) = e ≫ D.diagram := by
  rw [square, arrowAt_transpose, Category.assoc, T.target]

theorem square_terminal :
    T.square (stagePath (⊤ : J)) = F := by
  rw [square, T.terminal, arrowTranspose_involutive]

theorem stagePath_source_terminal :
    stagePath (⊤ : J) ≫ T.source = arrowAt F (stdSimplex.obj₀Equiv.symm 0) :=
  (T.square_source _).symm.trans (congrArg (fun e ↦ arrowAt e (stdSimplex.obj₀Equiv.symm 0)) T.square_terminal)

/-- The lifted initial diagram is constant at the source of the supplied
pullback edge. -/
theorem source_initial :
    restrict (bot_le : (⊥ : J) ≤ ⊤) T.source =
      SSet.const (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0) := by
  let : IsIso (stagePoint (⊥ : J)) := isIso_stagePoint_bot
  apply (cancel_epi (stagePoint (⊥ : J))).1
  rw [← stagePath_source, T.stagePath_source_terminal, SSet.comp_const]
  exact delta_one_comp_eq_const_edgeSource _

/-- The source diagram ends at the target of the supplied pullback edge. -/
theorem source_terminalPoint :
    stagePoint (⊤ : J) ≫ T.source =
      SSet.const (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) := by
  rw [← stagePath_target, Category.assoc, T.stagePath_source_terminal]
  exact delta_zero_comp_eq_const_edgeTarget _

/-- A supplied colimit cone in the original tower pulls back to a colimit
cone in the actual source diagram. -/
theorem isColimitDiagram_source {K : SSet.{u}}
    (hU : HasUniversalColimitsOfShape K C) (hC : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (q : simplicialRightCone K ⟶ nerve (Set.Iic (⊤ : J)))
    (hq : IsColimitDiagram (q ≫ D.diagram)) :
    IsColimitDiagram (q ≫ T.source) := by
  rw [source, ← Category.assoc]
  apply (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hC).1 hU
  · apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro e
    rw [← Category.assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 T.cartesian (e ≫ q)
  · rw [Category.assoc, T.target]
    exact hq

/-- Continuity of the literal source diagram uses the same ordinal chart
and the same original colimit cocone at every limit. -/
theorem continuous (hU : HasSmallUniversalColimits.{u,w} C) [Small.{w} J]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (j : J) (hj : Order.IsSuccLimit j) :
    IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top T.source) := by
  let hK : FunctorToTypes.Small.{w} (nerve (Set.Iio j)) := ContinuousOrdinalDiagrams.small_nerve (Set.Iio j)
  let q := (prefixCone j).hom ≫ nerveMap (closedInclusion (show j ≤ (⊤ : J) from le_top))
  have hq : IsColimitDiagram (q ≫ D.diagram) := by
    change IsColimitDiagram (((prefixCone j).hom ≫ nerveMap (closedInclusion le_top)) ≫ D.diagram)
    rw [Category.assoc]
    exact D.continuous j hj
  have h := T.isColimitDiagram_source (hU _) (hC _ hK) q hq
  rw [show q = (prefixCone j).hom ≫ nerveMap (closedInclusion le_top) from rfl,
    Category.assoc] at h
  exact h

end LocalAttachmentTower.CartesianPullback
end
end HigherToposTheory.PullbackStableSaturation

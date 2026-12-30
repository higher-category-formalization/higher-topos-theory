module

public import HigherToposTheory.Chapter6.PullbackStableSaturationSmallGeneration
public import HigherToposTheory.Chapter6.PullbackStableSaturationVaryingBase
public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import all HigherToposTheory.Chapter6.PullbackStableSaturationVaryingBase
import all HigherToposTheory.Chapter6.PullbackStableSaturationSmallGeneration
import all HigherToposTheory.Chapter6.PullbackStableSaturationFixedBase
import HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentPullback
import all HigherToposTheory.Chapter6.PullbackStableSaturationAttachmentComposite
import all HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import all LeanFormalizations.Quasicategories.RightConeAnodyne
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.TriangleLongEdgeAnodyne

/-!
# Moving pullbacks along the regular attachment tower

In [HTT Proposition 6.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=589),
the two outside objects stay fixed as the center of the cospan moves
through the supplied attachment tower. At a limit, the comparison from
the initial pullback is indexed by the original strict prefix and evaluated
at its colimit vertex.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w i

namespace HigherToposTheory.PullbackStableSaturation

open LocalEquivalences ContinuousOrdinalDiagrams

noncomputable section

local notation "P" => Δ[0]
local notation "I" => Δ[1]
local notation "H" => Λ[2, 2]
local notation "L" => simplicialLeftCone (H : SSet)
local notation "R[" K "]" => simplicialRightCone K

set_option backward.isDefEq.respectTransparency false

private theorem filtered_strictPrefix {J : Type u} [LinearOrder J] [OrderBot J]
    {j : J} (hj : ¬ IsMin j) : HigherToposTheory.IsFiltered (nerve (Set.Iio j)) := by
  classical
  apply (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
  intro A hA
  have hfin : A.Finite := (hasCardinalLT_aleph0_iff _).1 hA
  by_cases hne : A.Nonempty
  · let b := hfin.toFinset.max' (by simpa using hne)
    exact ⟨b, fun a ha ↦ Finset.le_max' _ _ (hfin.mem_toFinset.2 ha)⟩
  · exact ⟨⟨⊥, bot_lt_iff_ne_bot.mpr (fun h ↦ hj (h.symm ▸ isMin_bot))⟩,
      fun a ha ↦ False.elim (hne ⟨a, ha⟩)⟩

private theorem comparisonAt_bottomPrism {J : Type u} [LinearOrder J] [OrderBot J]
    {E : SSet.{u}} {j : J} (p : nerve (Set.Iic j) ⟶ E) (i : J) (hi : i ≤ j) :
    arrowAt (curry (FixedBase.bottomPrism j ≫ p)) (nerveEquiv.symm ⟨i, hi⟩) =
      stagePath i ≫ restrict hi p := by
  change edgeOfArrowVertex ((curry (FixedBase.bottomPrism j ≫ p)).app _ _) = _
  rw [LocalEquivalences.edgeAt_curry, ← Category.assoc, FixedBase.bottomPrism_edge]
  exact Category.assoc _ _ _

private theorem bottomPrism_eval {J : Type u} [LinearOrder J] [OrderBot J]
    {E C : SSet.{u}} {j : J} (p : nerve (Set.Iic j) ⟶ E) (f : E ⟶ C) :
    curry (FixedBase.bottomPrism j ≫ p) ≫ (ihom I).map f =
      curry (FixedBase.bottomPrism j ≫ p ≫ f) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, uncurry_curry, Category.assoc]

/-- Every limit step uses the cospan cone at the original initial vertex and
the actual colimit of the moving centers. The apex arrows are the actual
first-to-stage arrows of the supplied diagram of pullback cones. -/
theorem mem_varyingBase_prefix_limit {J : Type u} [LinearOrder J] [OrderBot J]
    [Small.{w} J] {C : SSet.{u}} [C.Quasicategory] {T : Set (I ⟶ C)} {j : J}
    (hj : ¬ IsMin j)
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hColim : ∀ d : nerve (Set.Iio j) ⟶ C, ∃ c, IsInfinityColimit d c)
    (p : nerve (Set.Iic j) ⟶ (ihom (L : SSet.{u})).obj C)
    (hp : ∀ x : (nerve (Set.Iic j)) _⦋0⦌, IsLimitDiagram
      (uncurry' ((SSet.unitHomEquiv _).symm (p.app (op ⦋0⦌) x))))
    (hOutside : ∀ k : Fin 2, ∃ x, p ≫ (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫
      evalAtVertex (cospanOutside k) C = SSet.const x)
    (hCenter : IsColimitDiagram ((prefixCone j).hom ≫ p ≫
      (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫ evalAtVertex cospanCenter C))
    (hEarlier : ∀ i : Set.Iio j, stagePath i.val ≫ restrict i.2.le
      (p ≫ evalAtVertex pullbackConeApex C) ∈ strongClosure.{u,w} T) :
    stagePath j ≫ p ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} T := by
  let K := nerve (Set.Iio j)
  let E := (ihom (L : SSet.{u})).obj C
  let c := (prefixCone j).hom
  let Q := c ≫ curry (FixedBase.bottomPrism j ≫ p)
  have hEnd (k : Fin 2) : Q ≫ arrowEndpoint E k =
      c ≫ (if k = 0 then SSet.const (nerveEquiv.symm (⟨⊥, bot_le⟩ : Set.Iic j))
        else 𝟙 _) ≫ p := by
    dsimp only [Q]
    rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint k _),
      FixedBase.bottomPrism_endpoint]
  have hQ : IsColimitDiagram (pullbackComparisonCocone Q) := by
    apply isColimitDiagram_varyingBase_limit hPullback hComm (small_nerve _)
      (filtered_strictPrefix hj) hColim Q
    · intro k x
      change IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm
        ((Q ≫ arrowEndpoint E k).app (op ⦋0⦌) x)))
      rw [hEnd]
      exact hp _
    · rw [hEnd 0, ite_eq_left rfl, SSet.const_comp, SSet.comp_const]
      exact ⟨_, rfl⟩
    · intro k
      obtain ⟨x, hx⟩ := hOutside k
      refine ⟨x, ?_⟩
      change Q ≫ arrowEndpoint E 1 ≫ _ = _
      rw [← Category.assoc Q, hEnd 1]
      simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Category.id_comp, Category.assoc,
        hx, SSet.comp_const]
    · change IsColimitDiagram (Q ≫ arrowEndpoint E 1 ≫ _)
      rw [← Category.assoc Q, hEnd 1]
      simpa only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Category.id_comp, Category.assoc] using hCenter
  have hEval : pullbackComparisonCocone Q =
      c ≫ curry (FixedBase.bottomPrism j ≫ (p ≫ evalAtVertex pullbackConeApex C)) := by
    dsimp only [Q, pullbackComparisonCocone]
    rw [Category.assoc, bottomPrism_eval]
  rw [hEval] at hQ
  have hm := mem_strongClosure_of_comparison_colimit (C := C) (S := T)
    (small_nerve (Set.Iio j)) _ hQ
    (by
      intro k
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
      rw [← Category.assoc, prefixCone_base]
      change arrowAt (curry (FixedBase.bottomPrism j ≫ _))
        ((nerveMap (intoClosed j)).app _ (ComposableArrows.mk₀ a)) ∈ _
      rw [nerveMap_app_mk₀]
      exact (comparisonAt_bottomPrism _ a.val a.2.le).symm ▸ hEarlier a)
  change arrowAt _ (SSet.yonedaEquiv (simplicialRightConePoint.app K)) ∈ _ at hm
  rw [arrowAt_comp_vertex, ← Category.assoc] at hm
  change edgeOfArrowVertex (SSet.yonedaEquiv (stagePoint j ≫
    curry (FixedBase.bottomPrism j ≫ (p ≫ evalAtVertex pullbackConeApex C)))) ∈ _ at hm
  rw [← arrowAt_comp_vertex, stagePoint_eq_const, SSet.yonedaEquiv_const,
    comparisonAt_bottomPrism, restrict_refl] at hm
  exact hm

/-- Transfinite composition on a supplied diagram of pullback cones. The
center and both outside vertices are read from that same diagram. -/
theorem mem_varyingBase_continuous {J : Type u} [LinearOrder J] [OrderBot J]
    [OrderTop J] [SuccOrder J] [WellFoundedLT J] [Small.{w} J]
    {C : SSet.{u}} [C.Quasicategory] {T : Set (I ⟶ C)}
    (hInit : HasInitialObject C)
    (hPullback : ∀ d : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit d c)
    (hComm : HasPullbacksCommutingWithFilteredColimits.{u,w} C)
    (hColim : ∀ K : SSet.{u}, FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (p : nerve (Set.Iic (⊤ : J)) ⟶ (ihom (L : SSet.{u})).obj C)
    (hp : ∀ x : (nerve (Set.Iic (⊤ : J))) _⦋0⦌, IsLimitDiagram
      (uncurry' ((SSet.unitHomEquiv _).symm (p.app (op ⦋0⦌) x))))
    (hOutside : ∀ k : Fin 2, ∃ x, p ≫ (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫
      evalAtVertex (cospanOutside k) C = SSet.const x)
    (hCenter : ∀ j : J, Order.IsSuccLimit j → IsColimitDiagram ((prefixCone j).hom ≫
      restrict le_top p ≫ (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫
      evalAtVertex cospanCenter C))
    (hStep : ∀ (j : J) (hj : j < ⊤),
      successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫
      restrict (Order.succ_le_of_lt hj) (p ≫ evalAtVertex pullbackConeApex C) ∈ strongClosure.{u,w} T) :
    stagePath (⊤ : J) ≫ p ≫ evalAtVertex pullbackConeApex C ∈ strongClosure.{u,w} T := by
  let E := p ≫ evalAtVertex pullbackConeApex C
  let hT := isStronglySaturated_strongClosure.{u,w} T
  have hPath (j : J) : stagePath j ≫ restrict le_top E ∈ strongClosure.{u,w} T := by
    refine SuccOrder.limitRecOn j ?_ ?_ ?_
    · intro j hj
      rw [isMin_iff_eq_bot.1 hj, FixedBase.firstPath_eq_const]
      exact FixedBase.equiv_mem hT hInit (isEquivalenceEdge_const _)
    · intro j hj ih
      have hlt : j < ⊤ := lt_of_le_of_ne le_top fun e ↦ hj (e.symm ▸ isMax_top)
      obtain ⟨t, ht₂, ht₀, ht₁⟩ := exists_segment_triangle (bot_le : (⊥ : J) ≤ j)
        (Order.le_succ j) (restrict (Order.succ_le_of_lt hlt) E)
      rw [stagePath, ← ht₁]
      apply (hT.twoOfThree t).1
      · rwa [ht₂, restrict_restrict]
      · rw [ht₀, ← successorEdge_eq_segmentEdge j hj]
        exact hStep j hlt
    · intro j hj ih
      let pj := restrict (show j ≤ ⊤ from le_top) p
      have h := mem_varyingBase_prefix_limit (T := T) hj.not_isMin hPullback hComm
        (hColim _ (small_nerve (Set.Iio j))) pj
        (fun x ↦ hp ((nerveMap (closedInclusion le_top)).app _ x)) ?_ (hCenter j hj) ?_
      · exact h
      · intro k
        obtain ⟨x, hx⟩ := hOutside k
        exact ⟨x, by simp only [pj, restrict, Category.assoc, hx, SSet.comp_const]⟩
      · intro a
        change stagePath a.val ≫ restrict a.2.le
          (restrict le_top E) ∈ strongClosure.{u,w} T
        rw [restrict_restrict]
        exact ih a a.2
  simpa only [restrict_refl, E] using hPath ⊤

private structure MovingConeFamily {B C : SSet.{u}} (x : Fin 2 → (P ⟶ C)) (d : B ⟶ C) where
  sectionMap (k : Fin 2) : B ⟶ simplicialUndercategory (x k)
  projection (k : Fin 2) : sectionMap k ≫ simplicialUndercategoryProjection (x k) = d
  cone : (L : SSet.{u}) ⊗ B ⟶ C
  leg (k : Fin 2) : ((outsideLeg k ≫ simplicialLeftConeDiagram.app (H : SSet.{u})) ▷ B) ≫
    cone = jointSourceArrowFamily (𝟙 P) (sectionMap k)
  isLimit (a : P ⟶ B) : IsLimitDiagram (secondSlice L a ≫ cone)

private def MovingConeFamily.restrict {A B C : SSet.{u}} {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C}
    (F : MovingConeFamily x d) (j : A ⟶ B) : MovingConeFamily x (j ≫ d) where
  sectionMap k := j ≫ F.sectionMap k
  projection k := by rw [Category.assoc, F.projection]
  cone := (L ◁ j) ≫ F.cone
  leg k := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, F.leg, jointSourceArrowFamily_natural]
  isLimit a := by
    rw [← Category.assoc, secondSlice_whiskerLeft j a (T := L)]
    exact F.isLimit _

private theorem cospanFamily_ext {B C : SSet.{u}} {f g : (H : SSet.{u}) ⊗ B ⟶ C}
    (h : ∀ k : Fin 2, (outsideLeg k ▷ B) ≫ f = (outsideLeg k ▷ B) ≫ g) : f = g :=
  (horn₂₂.isPushout.map (tensorRight B)).hom_ext (h 0) (h 1)

private theorem vertexInLeg_general {B : SSet.{u}} (k e : Fin 2) :
    firstSlice (stdSimplex.δ e.rev ≫ outsideLeg k : P ⟶ (H : SSet.{u})) B =
      leftCylinderEndpoint e B ≫ (outsideLeg k ▷ B) := by
  apply CartesianMonoidalCategory.hom_ext
  · fin_cases e <;>
      simp [firstSlice, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
  · simp [firstSlice, leftCylinderEndpoint]

private theorem MovingConeFamily.outside {B C : SSet.{u}} {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C}
    (F : MovingConeFamily x d) (k : Fin 2) :
    curry F.cone ≫ (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫
      evalAtVertex (cospanOutside k) C = SSet.const (SSet.yonedaEquiv (x k)) := by
  rw [← Category.assoc, comp_evalAtVertex, uncurry_pre_app, uncurry_curry]
  have h : SSet.yonedaEquiv.symm (cospanOutside.{u} k) = stdSimplex.δ (1 : Fin 2) ≫ outsideLeg k := by
    fin_cases k <;> exact Equiv.symm_apply_apply _ _
  change firstSlice (SSet.yonedaEquiv.symm (cospanOutside.{u} k)) B ≫
      (simplicialLeftConeDiagram.app (H : SSet.{u}) ▷ B) ≫ F.cone = _
  rw [h]
  change firstSlice (stdSimplex.δ (0 : Fin 2).rev ≫ outsideLeg k) B ≫
    (simplicialLeftConeDiagram.app (H : SSet.{u}) ▷ B) ≫ F.cone = _
  rw [vertexInLeg_general, Category.assoc, ← comp_whiskerRight_assoc, F.leg,
    jointSourceArrowFamily_zero, Category.id_comp]
  have hx : x k = SSet.const (SSet.yonedaEquiv (x k)) :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  exact (congrArg (stdSimplex.isTerminalObj₀.from B ≫ ·) hx).trans (SSet.comp_const _ _)

private theorem MovingConeFamily.center {B C : SSet.{u}} {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C}
    (F : MovingConeFamily x d) :
    curry F.cone ≫ (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{u}))).app C ≫
      evalAtVertex cospanCenter C = d := by
  rw [← Category.assoc, comp_evalAtVertex, uncurry_pre_app, uncurry_curry]
  change firstSlice (SSet.yonedaEquiv.symm cospanCenter.{u}) B ≫
    (simplicialLeftConeDiagram.app (H : SSet.{u}) ▷ B) ≫ F.cone = _
  rw [show SSet.yonedaEquiv.symm cospanCenter.{u} =
    (stdSimplex.δ (1 : Fin 2).rev ≫ outsideLeg (0 : Fin 2)) from Equiv.symm_apply_apply _ _,
    vertexInLeg_general, Category.assoc, ← comp_whiskerRight_assoc,
    F.leg, jointSourceArrowFamily_one, F.projection]

private theorem MovingConeFamily.triangles {B C : SSet.{u}} {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C}
    (F : MovingConeFamily x d) (e : (I : SSet.{u}) ⟶ B) :
    ∃ t : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C),
      (∀ k, stdSimplex.δ (0 : Fin 3) ≫ t k = e ≫ d) ∧
      ∀ k, ((outsideLeg k ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫
        uncurry (e ≫ curry F.cone) = centerLegTriangleMap ≫ t k := by
  have h (k : Fin 2) := jointSourceArrowFamily_triangle (𝟙 P) (F.sectionMap k) e
  choose t ht₀ ht using h
  refine ⟨t, fun k ↦ (ht₀ k).trans (by rw [F.projection]), fun k ↦ ?_⟩
  rw [uncurry_natural_left, uncurry_curry]
  change ((outsideLeg k ≫ simplicialLeftConeDiagram.app (H : SSet.{u})) ▷ I) ≫
    (L ◁ e) ≫ F.cone = _
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, F.leg, ht]

private theorem MovingConeFamily.limits {B C : SSet.{u}} {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C}
    (F : MovingConeFamily x d) (a : B _⦋0⦌) :
    IsLimitDiagram (uncurry' ((SSet.unitHomEquiv _).symm ((curry F.cone).app (op ⦋0⦌) a))) := by
  have h := vertexCone_eq_slice (curry F.cone) (SSet.yonedaEquiv.symm a)
  rw [Equiv.apply_symm_apply, coneVertex_eq_unit, uncurry_curry] at h
  exact h.symm ▸ F.isLimit _

/-- Extend both undercategory sections over the prescribed center diagram,
then lift the resulting cospan diagram with its entire given cone restriction. -/
private theorem MovingConeFamily.extend {A B C : SSet.{u}} [C.Quasicategory]
    {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C} (j : A ⟶ B) [Mono j] (hj : leftAnodyneExtensions j)
    (F : MovingConeFamily x (j ≫ d))
    (hPullback : ∀ f : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit f c) :
    ∃ G : MovingConeFamily x d, (L ◁ j) ≫ G.cone = F.cone := by
  have hLift (k : Fin 2) :
      ∃ s : B ⟶ simplicialUndercategory (x k),
        j ≫ s = F.sectionMap k ∧ s ≫ simplicialUndercategoryProjection (x k) = d := by
    let π := simplicialUndercategoryProjection (x k)
    have hπ := (isLeftFibration_iff_leftFibrations π).1 (isLeftFibration_simplicialUndercategoryProjection _)
    let sq : CommSq (F.sectionMap k) j π d := ⟨F.projection k⟩
    obtain ⟨fill⟩ := ((hj π hπ).sq_hasLift sq).exists_lift
    exact ⟨fill.l, fill.fac_left, fill.fac_right⟩
  choose g hg hProj using hLift
  let a (k : Fin 2) := jointSourceArrowFamily (𝟙 P) (g k)
  have hCenter (k : Fin 2) : (stdSimplex.δ (0 : Fin 2) ▷ B) ≫ a k = snd P B ≫ d := by
    have e : stdSimplex.δ (0 : Fin 2) ▷ B = snd P B ≫ leftCylinderEndpoint 1 B := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    rw [e, Category.assoc, jointSourceArrowFamily_one, hProj]
  let po := horn₂₂.isPushout.map (tensorRight B)
  have hGlue : (stdSimplex.δ (0 : Fin 2) ▷ B) ≫ a 0 =
      (stdSimplex.δ (0 : Fin 2) ▷ B) ≫ a 1 := (hCenter 0).trans (hCenter 1).symm
  let b := po.desc (a 0) (a 1) hGlue
  have hb (k : Fin 2) : (outsideLeg k ▷ B) ≫ b = a k := by
    fin_cases k
    · exact po.inl_desc _ _ hGlue
    · exact po.inr_desc _ _ hGlue
  have hBase : (simplicialLeftConeDiagram.app (H : SSet.{u}) ▷ A) ≫ F.cone = ((H : SSet.{u}) ◁ j) ≫ b := by
    apply cospanFamily_ext
    intro k
    rw [← comp_whiskerRight_assoc, F.leg, ← Category.assoc, ← whisker_exchange,
      Category.assoc, hb, show a k = _ from rfl, jointSourceArrowFamily_natural, hg]
  let : InnerFibration horn22IsoNerveCospan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : (H : SSet.{u}).Quasicategory := quasicategory_of_innerFibration horn22IsoNerveCospan.{u}.hom
  obtain ⟨c, hc, hcb, hlim⟩ := lift_limitConeFamily j hPullback F.cone b F.isLimit hBase
  refine ⟨⟨g, hProj, c, fun k ↦ ?_, hlim⟩, hc⟩
  rw [comp_whiskerRight_assoc, hcb, hb]


set_option maxHeartbeats 800000 in
private theorem leftAnodyne_join_point {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    leftAnodyneExtensions (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P : SSet.{u}) ×ₘ f)) := by
  let O := SSet.opFunctor.{u}
  let e := stdSimplex.opIso.{u} ⦋0⦌
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let g := J.map (𝟙 (P : SSet.{u}) ×ₘ f)
  let a := simplicialJoinOpIso P A ≪≫ J.mapIso ((Iso.refl A.op).prod e)
  let b := simplicialJoinOpIso P B ≪≫ J.mapIso ((Iso.refl B.op).prod e)
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : Mono (O.map f) := O.map_mono f
  have h : O.map g ≫ b.hom = a.hom ≫ J.map (O.map f ×ₘ 𝟙 (P : SSet.{u})) := by
    dsimp only [a, b, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← Category.assoc (O.map g)]
    have he := simplicialJoinOpIso_naturality (𝟙 (P : SSet.{u})) f
    rw [O.map_id] at he
    change (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (P : SSet.{u}) ×ₘ f)) ≫ _) ≫ _ = _
    rw [he]
    change (simplicialJoinOpIso P A).hom ≫ J.map (O.map f ×ₘ 𝟙 (O.obj P)) ≫
      J.map ((Iso.refl B.op).prod e).hom = _
    simp only [Category.assoc, ← Functor.map_comp, Iso.prod_hom, Iso.refl_hom, prod_comp,
      Category.comp_id, Category.id_comp]
    have hp :
        ((O.map f ≫ 𝟙 (O.obj B)) ×ₘ (𝟙 (O.obj (P : SSet.{u})) ≫ e.hom)) =
          (O.map f ×ₘ e.hom) := by
      rw [Category.comp_id, Category.id_comp]
    exact congrArg (fun k ↦ (simplicialJoinOpIso P A).hom ≫ J.map k) hp
  exact (leftAnodyneExtensions_iff_op_rightAnodyneExtensions g).2
    ((rightFibrations.llp.arrow_mk_iso_iff (Arrow.isoMk a b h.symm)).2
      (rightAnodyneExtensions_simplicialJoin_map_point (O.map f)))

private theorem mono_simplex_point {A : SSet.{u}} (f : (P : SSet.{u}) ⟶ A) : Mono f := by
  let (d : SimplexCategoryᵒᵖ) : Mono (f.app d) :=
    (mono_iff_injective _).2 (fun a b _ ↦ stdSimplex.objEquiv.injective (by
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
  exact NatTrans.mono_of_mono_app _

/-- The first-to-last interval is left anodyne when the endpoints are
distinct. Identify the closed segment with the left cone on its stages
strictly above the first stage. -/
private theorem stagePath_leftAnodyne {J : Type u} [LinearOrder J] [OrderBot J]
    {j : J} (hj : (⊥ : J) < j) : leftAnodyneExtensions (stagePath j) := by
  let A := ULift.{u} (Fin 1)
  let B := {k : Set.Iic j // (⊥ : J) < k.val}
  let a : A ↪o Set.Iic j :=
    { toFun := fun _ ↦ ⟨⊥, bot_le⟩
      inj' := fun {_ _} _ ↦ Subsingleton.elim _ _
      map_rel_iff' := by intro x y; have e : x = y := Subsingleton.elim _ _; subst y; simp }
  let b : B ↪o Set.Iic j :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  let hlt : ∀ (y : A) (z : B), a y < b z := fun _ z ↦ z.2
  have hcover (y : Set.Iic j) : y ∈ Set.range a ∨ y ∈ Set.range b := by
    by_cases hy : y.val = ⊥
    · exact Or.inl ⟨ULift.up 0, Subtype.ext hy.symm⟩
    · exact Or.inr ⟨⟨y, bot_lt_iff_ne_bot.2 hy⟩, rfl⟩
  let Btop : B := ⟨⟨j, le_rfl⟩, hj⟩
  let f : (P : SSet.{u}) ⟶ nerve B := SSet.const (nerveEquiv.symm Btop)
  let chart : LeanFormalizations.Quasicategories.simplicialJoin (P : SSet.{u}) (nerve B) ≅ nerve (Set.Iic j) :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 0).prod (Iso.refl (nerve B))) ≪≫
      (nerveJoinIso A B).symm ≪≫ appendIso a b hlt hcover
  let q := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (P : SSet.{u}) ×ₘ f) ≫ chart.hom
  have hq : q = stagePath j := by
    have hδ (k : Fin 2) :
        stdSimplex.δ k ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
          if k = 0 then LeanFormalizations.Quasicategories.simplicialJoinInr P P else LeanFormalizations.Quasicategories.simplicialJoinInl P P := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      fin_cases k
      · change stdSimplex.δ (0 : Fin 2) = LeanFormalizations.Quasicategories.simplicialJoinInr P P ≫ _
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      · change stdSimplex.δ (1 : Fin 2) = LeanFormalizations.Quasicategories.simplicialJoinInl P P ≫ _
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ q =
        SSet.const (nerveEquiv.symm (⟨⊥, bot_le⟩ : Set.Iic j)) := by
      dsimp only [q, chart, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), hδ, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl P P), LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
      simp only [Iso.prod_hom, Iso.refl_hom]
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl P (nerve B)),
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl (nerve A) (nerve B)),
        nerveJoinIso_inl]
      apply (SSet.yonedaEquiv (X := nerve (Set.Iic j)) (n := ⦋0⦌)).injective
      rw [SSet.yonedaEquiv_const]
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ q =
        SSet.const (nerveEquiv.symm (⟨j, le_rfl⟩ : Set.Iic j)) := by
      dsimp only [q, chart, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), hδ, ite_eq_left rfl]
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr P P), LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc]
      simp only [Iso.prod_hom, Iso.refl_hom]
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr P (nerve B)),
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve A) (nerve B)),
        nerveJoinIso_inr, SSet.const_comp]
      rfl
    have hs := congrArg SSet.yonedaEquiv hsrc
    have ht := congrArg SSet.yonedaEquiv htgt
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hs ht
    apply SSet.yonedaEquiv.injective
    rw [stagePath, segmentEdge, Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases k
    · exact CategoryTheory.Functor.congr_obj hs 0
    · exact CategoryTheory.Functor.congr_obj ht 0
  rw [← hq]
  let : Mono f := mono_simplex_point f
  exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _)
    (leftFibrations.llp.comp_mem _ _ (leftAnodyne_join_point f) (leftFibrations.llp.of_isIso _))

private theorem stagePath_mono {J : Type u} [LinearOrder J] [OrderBot J]
    {j : J} (hj : (⊥ : J) < j) : Mono (stagePath j) :=
  anodyneExtensions_le_monomorphisms _ (leftAnodyneExtensions_le_anodyneExtensions _ (stagePath_leftAnodyne hj))

private theorem MovingConeFamily.apexEquivalence {C : SSet.{u}} [C.Quasicategory]
    {x : Fin 2 → (P ⟶ C)} {d : (I : SSet.{u}) ⟶ C} (F : MovingConeFamily x d)
    (hPullback : ∀ g : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit g c)
    (hd : IsEquivalenceEdge d) :
    IsEquivalenceEdge (curry F.cone ≫ evalAtVertex pullbackConeApex C) := by
  let l := simplicialLeftConeDiagram.app (H : SSet.{u})
  let r := curry F.cone ≫ (MonoidalClosed.pre l).app C
  have hr : IsEquivalenceEdge r := by
    apply (isEquivalenceEdge_iff_pointwise r).2
    intro v
    rw [← comp_evalAtVertex]
    rcases cospan_vertex_center_or_outside v with rfl | ⟨k, rfl⟩
    · exact F.center.symm ▸ hd
    · rw [show r ≫ evalAtVertex (cospanOutside k) C =
        SSet.const (SSet.yonedaEquiv (x k)) from F.outside k]
      exact isEquivalenceEdge_const _
  let j : (I : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let : Mono j := anodyneExtensions_le_monomorphisms _
    anodyneExtensions_coherentIso_forwardEdge
  obtain ⟨b, hb⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension r).1
    ((isIso_homMk_iff_nonempty_invStruct _).1 hr)
  let : InnerFibration horn22IsoNerveCospan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : (H : SSet.{u}).Quasicategory := quasicategory_of_innerFibration horn22IsoNerveCospan.{u}.hom
  have hBase : (l ▷ I) ≫ F.cone = ((H : SSet.{u}) ◁ j) ≫ uncurry b := by
    rw [← uncurry_natural_left, hb]
    change _ = uncurry (curry F.cone ≫ (MonoidalClosed.pre l).app C)
    rw [uncurry_pre_app, uncurry_curry]
  obtain ⟨c, hc, _, _⟩ := lift_limitConeFamily j hPullback F.cone (uncurry b) F.isLimit hBase
  have he : j ≫ curry c = curry F.cone := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hc]
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  apply (nonempty_invStruct_iff_exists_coherentIso_extension _).2
  exact ⟨curry c ≫ evalAtVertex pullbackConeApex C, by rw [← Category.assoc, he]⟩


private theorem edgePoint_whisker {B D : SSet.{u}} (g : (I : SSet.{u}) ⟶ D) (k : Fin 2) :
    leftCylinderEndpoint k B ≫ (g ▷ B) = firstSlice (stdSimplex.δ k.rev ≫ g) B := by
  apply CartesianMonoidalCategory.hom_ext
  · fin_cases k <;>
      simp [firstSlice, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.const_comp]
  · simp [firstSlice, leftCylinderEndpoint]

private theorem jointSourceArrowFamily_of_triangle {C : SSet.{u}} (t : (Δ[2] : SSet.{u}) ⟶ C) :
    ∃ b : (I : SSet.{u}) ⟶ simplicialUndercategory (outsideTriangleSource t),
      b ≫ simplicialUndercategoryProjection (outsideTriangleSource t) = stdSimplex.δ (0 : Fin 3) ≫ t ∧
      jointSourceArrowFamily (𝟙 P) b = centerLegTriangleMap ≫ t := by
  let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1
  let a := (simplicialUndercategoryHomEquiv (outsideTriangleSource t) (I : SSet.{u})).symm
    ⟨j.hom ≫ t, rfl⟩
  have ha : (simplicialUndercategoryHomEquiv (outsideTriangleSource t) (I : SSet.{u}) a).val =
      j.hom ≫ t := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h : jointSourceArrowFamily (𝟙 P) a = centerLegTriangleMap ≫ t := by
    dsimp only [jointSourceArrowFamily]
    rw [ha, show (𝟙 (P : SSet.{u}) ×ₘ 𝟙 (I : SSet.{u})) = 𝟙 (P, I) from rfl,
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) cylinderToPrefixJoin_interval)
  refine ⟨a, ?_, h⟩
  rw [← centerLegTriangleMap_center, Category.assoc, ← h, jointSourceArrowFamily_one]

private theorem exists_movingConeFamily_of_triangles {C : SSet.{u}} [C.Quasicategory]
    (hPullback : ∀ g : (H : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit g c)
    (d : (I : SSet.{u}) ⟶ C) (t : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ C))
    (ht : ∀ k, stdSimplex.δ (0 : Fin 3) ≫ t k = d)
    (p : Fin 2 → ((L : SSet.{u}) ⟶ C)) (hp : ∀ k, IsLimitDiagram (p k))
    (hLeg : ∀ k e : Fin 2, (outsideLeg k ≫ simplicialLeftConeDiagram.app (H : SSet.{u})) ≫ p e =
      stdSimplex.δ (if e = 0 then (2 : Fin 3) else 1) ≫ t k) :
    ∃ F : MovingConeFamily (fun k ↦ outsideTriangleSource (t k)) d,
      ∀ e : Fin 2, secondSlice L (SSet.const (stdSimplex.obj₀Equiv.symm e)) ≫ F.cone = p e := by
  choose g hg ha using fun k ↦ jointSourceArrowFamily_of_triangle (t k)
  let a (k : Fin 2) := jointSourceArrowFamily (𝟙 P) (g k)
  let po := horn₂₂.isPushout.map (tensorRight (I : SSet.{u}))
  have he : stdSimplex.δ (0 : Fin 2) ▷ (I : SSet.{u}) = snd P I ≫ leftCylinderEndpoint 1 I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
  have haCenter (k : Fin 2) : (stdSimplex.δ (0 : Fin 2) ▷ I) ≫ a k = snd P I ≫ d := by
    rw [he, Category.assoc, show a k = _ from rfl, jointSourceArrowFamily_one, hg, ht]
  let hglue := (haCenter 0).trans (haCenter 1).symm
  let b := po.desc (a 0) (a 1) hglue
  have hb (k : Fin 2) : (outsideLeg k ▷ I) ≫ b = a k := by
    fin_cases k
    · exact po.inl_desc _ _ hglue
    · exact po.inr_desc _ _ hglue
  let i := (boundary.{u} 1).ι
  let l := simplicialLeftConeDiagram.app (H : SSet.{u})
  let p' := bdPair (functionSpaceDiagramPoint (p 0)) (functionSpaceDiagramPoint (p 1))
  have hp' (e : Fin 2) :
      secondSlice L (bdEnd e) ≫ uncurry p' = p e := by
    rw [← vertexCone_eq_slice, ← SSet.yonedaEquiv_comp,
      bdPair_end (fun e ↦ functionSpaceDiagramPoint (p e)), functionSpaceDiagramPoint,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hLim (x : P ⟶ (boundary 1 : SSet.{u})) : IsLimitDiagram (secondSlice L x ≫ uncurry p') := by
    obtain ⟨e, rfl⟩ := bdEnd_jointly_surjective_point x
    rw [hp']
    exact hp _
  have hCompare : p' ≫ (MonoidalClosed.pre l).app C = i ≫ curry b := by
    apply bdPair_eq
    intro e
    have hEnd : (bdEnd e ≫ i) = SSet.const (stdSimplex.obj₀Equiv.symm e) := bdEnd_ι e
    have hLeft : secondSlice (H : SSet.{u}) (bdEnd e) ≫ uncurry
        (p' ≫ (MonoidalClosed.pre l).app C) = l ≫ p e := by
      have hl : (l ▷ (boundary 1 : SSet.{u})) ≫ uncurry p' =
        uncurry (p' ≫ (MonoidalClosed.pre l).app C) := (uncurry_pre_app _ _).symm
      rw [← hl]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ uncurry p') (secondSlice_whiskerRight l (bdEnd e))).trans
          ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) (hp' e))))
    have hRight : l ≫ p e = secondSlice (H : SSet.{u}) (bdEnd e ≫ i) ≫ b := by
      have hOne (k : Fin 2) :
          outsideLeg k ≫ l ≫ p e = outsideLeg k ≫ secondSlice (H : SSet.{u}) (bdEnd e ≫ i) ≫ b := by
        rw [← Category.assoc (outsideLeg k), hLeg, ← Category.assoc (outsideLeg k),
          ← secondSlice_whiskerRight, Category.assoc, hb, hEnd]
        change _ = secondSlice I (SSet.const (stdSimplex.obj₀Equiv.symm e)) ≫
          jointSourceArrowFamily (𝟙 P) (g k)
        rw [ha]
        fin_cases e
        · change stdSimplex.δ (2 : Fin 3) ≫ t k = SSet.ι₀ ≫ centerLegTriangleMap ≫ t k
          rw [← Category.assoc, centerLegTriangleMap_first]
        · change stdSimplex.δ (1 : Fin 3) ≫ t k = SSet.ι₁ ≫ centerLegTriangleMap ≫ t k
          rw [← Category.assoc, centerLegTriangleMap_last]
      exact horn₂₂.isPushout.hom_ext (hOne 0) (hOne 1)
    rw [← Category.assoc]
    apply SSet.yonedaEquiv.injective
    apply (functionSpaceVertexEquiv (H : SSet.{u}) C).symm.injective
    have hEq := hLeft.trans hRight
    have hEval₁ := vertexCone_eq_slice (p' ≫ (MonoidalClosed.pre l).app C) (bdEnd e)
    have hEval₂ := vertexCone_eq_slice (curry b) (bdEnd e ≫ i)
    rw [uncurry_curry] at hEval₂
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    rw [SSet.yonedaEquiv_comp] at hEval₂
    exact hEval₁.trans (hEq.trans hEval₂.symm)
  have hab : (l ▷ (boundary 1 : SSet.{u})) ≫ uncurry p' = ((H : SSet.{u}) ◁ i) ≫ b := by
    rw [← uncurry_pre_app, hCompare, uncurry_natural_left, uncurry_curry]
    rfl
  let : InnerFibration horn22IsoNerveCospan.{u}.hom := ⟨innerFibrations.of_isIso _⟩
  let : (H : SSet.{u}).Quasicategory := quasicategory_of_innerFibration horn22IsoNerveCospan.{u}.hom
  obtain ⟨c, hc, hcb, hclim⟩ := lift_limitConeFamily i hPullback (uncurry p') b hLim hab
  refine ⟨⟨g, fun k ↦ (hg k).trans (ht k), c, fun k ↦ ?_, hclim⟩, fun e ↦ ?_⟩
  · rw [comp_whiskerRight_assoc, hcb, hb]
  · rw [← bdEnd_ι, ← secondSlice_whiskerLeft i (bdEnd e) (T := L), Category.assoc, hc, hp']

private theorem cospanChartLeg {C : SSet.{u}} (F : (I : SSet.{u}) ⟶ (ihom I).obj C) (k : Fin 2) :
    (outsideLeg k ≫ simplicialLeftConeDiagram.app (H : SSet.{u})) ≫ arrowCoherentSquare F =
      if k = 0 then F ≫ arrowEndpoint C 1 else arrowAt F (stdSimplex.obj₀Equiv.symm 1) := by
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, horn22LeftConeIsoSquare_hom_eq]
  have hr : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = SSet.ι₁ ≫ uncurry F := by
    simpa only [curry_uncurry, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using
      arrowAt_curry (uncurry F) 1
  have hswap : leftCylinderEndpoint 1 (I : SSet.{u}) ≫ (β_ I I).hom = SSet.ι₁ := rfl
  have hswap' : SSet.ι₁ ≫ (β_ (I : SSet.{u}) I).hom = leftCylinderEndpoint 1 I := rfl
  fin_cases k
  · change horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app (H : SSet.{u}) ≫
      cospanConeProductIso.hom ≫ (β_ I I).hom ≫ uncurry F = F ≫ arrowEndpoint C 1
    change horn₂₂.ι₀₂ ≫ productSquareCospan ≫ (β_ I I).hom ≫ uncurry F = _
    rw [← Category.assoc horn₂₂.ι₀₂, productSquareCospan_first, ← Category.assoc SSet.ι₁,
      hswap', ← curry_arrowEndpoint, curry_uncurry]
  · change horn₂₂.ι₁₂ ≫ productSquareCospan ≫ (β_ I I).hom ≫ uncurry F =
      arrowAt F (stdSimplex.obj₀Equiv.symm 1)
    rw [← Category.assoc horn₂₂.ι₁₂, productSquareCospan_second]
    change leftCylinderEndpoint 1 I ≫ (β_ I I).hom ≫ uncurry F = _
    rw [← Category.assoc, hswap, hr]

set_option backward.isDefEq.respectTransparency false in
/-- The cone point of the triangle over a cospan leg is the join inclusion of the cone point. -/
private theorem triangle_apex (leg : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u})) :
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ cospanConeTriangle leg =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    cospanConeTriangle, Iso.hom_inv_id_assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[1] ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ leg) = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]

private abbrev coneToRightLeaf : (I : SSet.{u}) ⟶ L :=
  stdSimplex.δ (2 : Fin 3) ≫ cospanConeTriangle (outsideLeg 0)

private theorem coneToRightLeaf_apex :
    stdSimplex.δ (1 : Fin 2) ≫ coneToRightLeaf.{u} =
      LeanFormalizations.Quasicategories.simplicialJoinInl (P : SSet.{u}) (H : SSet.{u}) := by
  rw [coneToRightLeaf, ← Category.assoc]
  rw [show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) from
      (stdSimplex.map_comp _ _).symm.trans (congrArg stdSimplex.map (by decide))]
  exact triangle_apex _

private theorem coneToRightLeaf_leaf :
    stdSimplex.δ (0 : Fin 2) ≫ coneToRightLeaf.{u} =
      SSet.yonedaEquiv.symm (cospanOutside.{u} 0) ≫ simplicialLeftConeDiagram.app (H : SSet.{u}) := by
  have hFace : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg stdSimplex.map (by decide)
  rw [coneToRightLeaf, ← Category.assoc, hFace, Category.assoc, cospanConeTriangle_restrict]
  rfl

private theorem coneToRightLeaf_square {C : SSet.{u}} (F : (I : SSet.{u}) ⟶ (ihom I).obj C) :
    coneToRightLeaf ≫ arrowCoherentSquare F = SSet.ι₀ ≫ uncurry F := by
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, horn22LeftConeIsoSquare_hom_eq]
  change (stdSimplex.δ (2 : Fin 3) ≫ cospanConeTriangle horn₂₂.ι₀₂) ≫ _ = _
  simp only [Category.assoc, reassoc_of% cospanConeProductIso_triangleZero]
  have h : stdSimplex.δ (2 : Fin 3) ≫ squareTriangle (0 : Fin 2) ≫ (β_ (I : SSet.{u}) I).hom =
      SSet.ι₀ := by
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro k
    fin_cases k <;> rfl
  simpa only [Category.assoc] using congrArg (· ≫ uncurry F) h

section CommonRank

variable {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {S : Set ((I : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}}

private theorem commonRank_hasPullbacks (h : CommonCompactRank S κ) :
    ∀ d : (H : SSet.{max (u + 1) w}) ⟶ C, ∃ c, IsInfinityLimit d c :=
  (isCartesianFibration_arrowTarget_iff_cospanLimits (X := C)).1 h.arrowTargetCartesian

/-- The successor theorem applies to the exact pushout square and to the
given triangles in the two outside legs. The three presentations are
obtained at the common rank for the three original vertices. -/
theorem CommonCompactRank.mem_moving_attachment (h : CommonCompactRank S κ)
    (U : (I : SSet.{max (u + 1) w}) ⟶ (ihom I).obj C)
    (hU : IsColimitDiagram (arrowCoherentPushoutSquare U))
    (hu : CompactGenerators.{max (u + 1) w,u,u} κ S (arrowAt U (stdSimplex.obj₀Equiv.symm 0)))
    (t : Fin 2 → ((Δ[2] : SSet.{max (u + 1) w}) ⟶ C))
    (ht : ∀ k, stdSimplex.δ (0 : Fin 3) ≫ t k = arrowAt U (stdSimplex.obj₀Equiv.symm 1))
    (q : (I : SSet.{max (u + 1) w}) ⟶ (ihom L).obj C)
    (hq : ∀ k : Fin 2, IsLimitDiagram
      (secondSlice L (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ uncurry q))
    (hLeg : ∀ k, ((outsideLeg k ≫ simplicialLeftConeDiagram.app _) ▷ I) ≫ uncurry q =
      centerLegTriangleMap ≫ t k) :
    q ≫ evalAtVertex pullbackConeApex C ∈
      strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g} := by
  let c := arrowCoherentPushoutSquare U
  let gen := arrowAt U (stdSimplex.obj₀Equiv.symm 0)
  let step := arrowAt U (stdSimplex.obj₀Equiv.symm 1)
  have hRow (k : Fin 2) : arrowAt U (stdSimplex.obj₀Equiv.symm k) =
      (if k = 0 then SSet.ι₀ else SSet.ι₁) ≫ uncurry U := by
    simpa only [curry_uncurry] using arrowAt_curry (uncurry U) k
  have hgen : horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app _ ≫ c = gen := by
    change horn₂₀.ι₀₁ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{max (u + 1) w}) P ≫
      arrowCoherentPushoutSquare U = _
    dsimp only [gen]
    rw [← pushoutChart_uncurry, ← Category.assoc horn₂₀.ι₀₁, ← Category.assoc,
      spanBase_chart_first, hRow, ite_eq_left rfl]
  have hstep : attachmentBaseLeg ≫ c = step := by
    change attachmentBaseLeg ≫ arrowCoherentPushoutSquare U = _
    dsimp only [step]
    rw [← pushoutChart_uncurry, ← Category.assoc, attachmentBaseLeg_chart, hRow,
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  obtain ⟨K, hK, hFilt, cy, hcy, htip, hVertices⟩ := h.presentations (endpoint step 0)
  let : K.Quasicategory := hFilt.1
  refine mem_varyingBase_successor (commonRank_hasPullbacks h)
    (h.hasColimits _ smallHorn₂₀)
    (show HasSmallKappaFilteredColimits.{max (u + 1) w,u,u} C κ from
      ⟨inferInstance, h.regular, fun {K} hK _ d ↦ @h.colimits K hK d⟩)
    h.compactPullback (fun {_} hf ↦ h.pullback_mem_strongClosure hf)
    h.filteredPullbacks h.hasColimits hK hFilt cy hcy hVertices gen hu c hU hgen
    (by
      change simplicialJoinInr K P ≫ cy = _
      exact htip.trans ((congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hstep).trans
        (delta_one_comp_eq_const_edgeSource step)).symm)
    t (fun k ↦ (ht k).trans hstep.symm) ?_ q hq hLeg
  intro k
  let x := SSet.yonedaEquiv (outsideTriangleSource (t k))
  obtain ⟨K, hK, hFilt, d, hd, htip, hVertices⟩ := h.presentations x
  refine ⟨K, hFilt.1, hK, hFilt, d, hd, ?_, hVertices⟩
  change simplicialJoinInr K P ≫ d = _
  rw [htip, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem CommonCompactRank.mem_moving_round {M : Type (max (u + 1) w)}
    {f a : M → ((I : SSet.{max (u + 1) w}) ⟶ C)} {y : C _⦋0⦌}
    (h : CommonCompactRank S κ) (R : SmallFamilyAttachmentRound.{max (u + 1) w,u} y f a)
    (hf : ∀ m, CompactGenerators.{max (u + 1) w,u,u} κ S (f m))
    {x : Fin 2 → (P ⟶ C)} (F : MovingConeFamily x R.terminalEdge) :
    curry F.cone ≫ evalAtVertex pullbackConeApex C ∈
      strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g} := by
  let := R.order
  let := R.first
  let := R.last
  let := R.next
  let := R.wellFounded
  let := R.small
  let hInit := hasInitialObject_of_admitsSmallColimits h.colimits
  by_cases hbt : (⊥ : R.stages) = ⊤
  · have hd : IsEquivalenceEdge R.terminalEdge := by
      have aux (j : R.stages) (hj : ⊥ = j) (d : nerve (Set.Iic j) ⟶ C) :
          IsEquivalenceEdge (stagePath j ≫ d) := by
        cases hj
        rw [FixedBase.firstPath_eq_const]
        exact isEquivalenceEdge_const _
      exact aux _ hbt R.round.diagram
    exact FixedBase.equiv_mem (isStronglySaturated_strongClosure _) hInit
      (F.apexEquivalence (commonRank_hasPullbacks h) hd)
  have hb : (⊥ : R.stages) < ⊤ := lt_of_le_of_ne bot_le hbt
  let e := stagePath (⊤ : R.stages)
  let : Mono e := stagePath_mono hb
  obtain ⟨G, hG⟩ := F.extend e (stagePath_leftAnodyne hb) (commonRank_hasPullbacks h)
  have hEdge : e ≫ curry G.cone = curry F.cone := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, hG]
  rw [← hEdge, Category.assoc]
  apply mem_varyingBase_continuous hInit (commonRank_hasPullbacks h) h.filteredPullbacks
    h.hasColimits (curry G.cone) G.limits (fun k ↦ ⟨_, G.outside k⟩)
  · intro j hj
    have he : (prefixCone j).hom ≫ restrict le_top (curry G.cone) ≫
          (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{max (u + 1) w}))).app C ≫
          evalAtVertex cospanCenter C = (prefixCone j).hom ≫ restrict le_top R.round.diagram := by
      simp only [restrict, Category.assoc, G.center]
    rw [he]
    exact R.round.continuous j hj
  · intro j hj
    obtain ⟨U, hU, hGen, hStep, _⟩ := R.round.successor j hj
    let e' := successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫
      nerveMap (closedInclusion (Order.succ_le_of_lt hj))
    obtain ⟨t, ht, hleg⟩ := G.triangles e'
    have hStep' : arrowAt U (stdSimplex.obj₀Equiv.symm 1) = e' ≫ R.round.diagram := by
      simpa only [e', restrict, Category.assoc] using hStep
    have hlim (k : Fin 2) : IsLimitDiagram
        (secondSlice L (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ uncurry (e' ≫ curry G.cone)) := by
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, secondSlice_whiskerLeft e' _ (T := L)]
      exact G.isLimit _
    have hMem := h.mem_moving_attachment U hU (hGen.symm ▸ hf _) t
      (fun k ↦ (ht k).trans hStep'.symm) (e' ≫ curry G.cone) hlim hleg
    simpa only [e', restrict, Category.assoc] using hMem

private theorem CommonCompactRank.mem_moving_tower {J M : Type (max (u + 1) w)}
    [LinearOrder J] [OrderBot J] [OrderTop J] [SuccOrder J] [WellFoundedLT J] [Small.{u} J]
    {s : M → ((I : SSet.{max (u + 1) w}) ⟶ C)} {y : C _⦋0⦌}
    (h : CommonCompactRank S κ) (D : LocalAttachmentTower.{max (u + 1) w,u} (J := J) s y)
    (hTop : IsColimitDiagram ((prefixCone (⊤ : J)).hom ≫ D.diagram))
    (hs : ∀ m, CompactGenerators.{max (u + 1) w,u,u} κ S (s m))
    {x : Fin 2 → (P ⟶ C)} (F : MovingConeFamily x D.diagram) :
    stagePath (⊤ : J) ≫ curry F.cone ≫ evalAtVertex pullbackConeApex C ∈
      strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g} := by
  apply mem_varyingBase_continuous (hasInitialObject_of_admitsSmallColimits h.colimits)
    (commonRank_hasPullbacks h) h.filteredPullbacks h.hasColimits
    (curry F.cone) F.limits (fun k ↦ ⟨_, F.outside k⟩)
  · intro j hj
    have hCenter : (prefixCone j).hom ≫ restrict le_top (curry F.cone) ≫
        (MonoidalClosed.pre (simplicialLeftConeDiagram.app (H : SSet.{max (u + 1) w}))).app C ≫
        evalAtVertex cospanCenter C = (prefixCone j).hom ≫ restrict le_top D.diagram := by
      simp only [restrict, Category.assoc, F.center]
    rw [hCenter]
    by_cases he : j = ⊤
    · subst j
      simpa only [restrict_refl] using hTop
    · exact D.continuous j hj
  · intro j hj
    obtain ⟨_, _, R, hR⟩ := D.successor j hj
    let e := successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫
      nerveMap (closedInclusion (Order.succ_le_of_lt hj))
    have hR' : R.terminalEdge = e ≫ D.diagram := by
      simpa only [e, restrict, Category.assoc] using hR
    let G : MovingConeFamily x R.terminalEdge := hR'.symm ▸ F.restrict e
    have hCast {b₀ b₁ : (I : SSet.{max (u + 1) w}) ⟶ C} (eq : b₀ = b₁)
        (V : MovingConeFamily x b₀) : (eq ▸ V : MovingConeFamily x b₁).cone = V.cone := by
      cases eq
      rfl
    have hG : G.cone = (L ◁ e) ≫ F.cone := hCast hR'.symm (F.restrict e)
    have he : curry ((L ◁ e) ≫ F.cone) = e ≫ curry F.cone := by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    have hMem := h.mem_moving_round R (fun m ↦ hs m.1) G
    rw [hG, he] at hMem
    simpa only [e, restrict, Category.assoc] using hMem


private theorem MovingConeFamily.cone_cast {B C : SSet.{u}} {x : Fin 2 → (P ⟶ C)}
    {d d' : B ⟶ C} (e : d = d') (F : MovingConeFamily x d) :
    (e ▸ F : MovingConeFamily x d').cone = F.cone := by
  cases e
  rfl

private theorem MovingConeFamily.curry_restrict {A B C : SSet.{u}}
    {x : Fin 2 → (P ⟶ C)} {d : B ⟶ C} (F : MovingConeFamily x d) (j : A ⟶ B) :
    curry (F.restrict j).cone = j ≫ curry F.cone := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
  rfl

private theorem curry_of_cone_extension {A B C : SSet.{u}} {a : (L : SSet.{u}) ⊗ A ⟶ C}
    {b : (L : SSet.{u}) ⊗ B ⟶ C} {i : A ⟶ B} (h : (L ◁ i) ≫ b = a) :
    i ≫ curry b = curry a := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, h]

private theorem comp_evalAtVertex_firstSlice {A B C : SSet.{u}} (f : B ⟶ (ihom A).obj C)
    (x : P ⟶ A) : f ≫ evalAtVertex (SSet.yonedaEquiv x) C = firstSlice x B ≫ uncurry f := by
  rw [comp_evalAtVertex]
  have h : stdSimplex.isTerminalObj₀.from B ≫ x = SSet.const (SSet.yonedaEquiv x) := by
    have he : x = SSet.const (SSet.yonedaEquiv x) :=
      (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    exact (congrArg (stdSimplex.isTerminalObj₀.from B ≫ ·) he).trans (SSet.comp_const _ _)
  rw [firstSlice, h]

/-- The exact regular attachment tower satisfies the moving hypothesis of
HTT Proposition 6.2.1.2. The final comparison uses the two supplied
pullbacks and has literally the identity on their common outside object. -/
theorem CommonCompactRank.regularAttachmentMovingComparison (h : CommonCompactRank S κ)
    {J : Type u} (a : J → ((I : SSet.{max (u + 1) w}) ⟶ C))
    (ha : ∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j)) :
    RegularAttachmentMovingComparison S κ a := by
  let := regularAttachmentBot.{max (u + 1) w,u} κ
  let : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  intro f unit g D hTop e he hTerminal hf F G hF hG hFf hGg hBase
  obtain ⟨T, hT₂, hT₀, hT₁⟩ := hTerminal
  obtain ⟨tf, hf₂, hf₀, hf₁⟩ := hf
  obtain ⟨tb, hb₂, hb₀, hb₁⟩ := hBase
  let t : Fin 2 → ((Δ[2] : SSet.{max (u + 1) w}) ⟶ C) := Fin.cases tb (fun _ ↦ tf)
  let P₀ : Fin 2 → ((L : SSet.{max (u + 1) w}) ⟶ C) :=
    Fin.cases (arrowCoherentSquare F) (fun _ ↦ arrowCoherentSquare G)
  have hLeg (k j : Fin 2) :
      (outsideLeg k ≫ simplicialLeftConeDiagram.app (H : SSet.{max (u + 1) w})) ≫ P₀ j =
        stdSimplex.δ (if j = 0 then (2 : Fin 3) else 1) ≫ t k := by
    fin_cases k <;> fin_cases j
    · exact (cospanChartLeg F 0).trans hb₂.symm
    · exact (cospanChartLeg G 0).trans hb₁.symm
    · exact (cospanChartLeg F 1).trans (hFf.trans hf₂.symm)
    · exact (cospanChartLeg G 1).trans (hGg.trans hf₁.symm)
  have ht (k : Fin 2) : stdSimplex.δ (0 : Fin 3) ≫ t k = unit := by
    fin_cases k
    · exact hb₀
    · exact hf₀
  obtain ⟨Punit, hP⟩ := exists_movingConeFamily_of_triangles (commonRank_hasPullbacks h)
    unit t ht P₀ (fun k ↦ Fin.cases hF (fun _ ↦ hG) k) hLeg
  let x (k : Fin 2) := outsideTriangleSource (t k)
  let Qlong : MovingConeFamily x (stdSimplex.δ (1 : Fin 3) ≫ T) := hT₁.symm ▸ Punit
  have hj := leftAnodyneExtensions_longEdgeTwoSimplex.{max (u + 1) w}
  let : Mono (stdSimplex.δ.{max (u + 1) w} (1 : Fin 3)) := inferInstance
  obtain ⟨Q, hQ⟩ := Qlong.extend (stdSimplex.δ (1 : Fin 3)) hj (commonRank_hasPullbacks h)
  have hLong : stdSimplex.δ (1 : Fin 3) ≫ curry Q.cone = curry Punit.cone :=
    curry_of_cone_extension (hQ.trans (MovingConeFamily.cone_cast hT₁.symm Punit))
  let U := RegularAttachmentStages.{max (u + 1) w,u} κ
  let : Small.{u} U :=
    Small.mk' (Equiv.optionCongr (Equiv.ulift : ULift.{max (u + 1) w} κ.ord.ToType ≃ κ.ord.ToType))
  let j := stagePath (⊤ : U)
  have hjTop : (⊥ : U) < ⊤ := regularAttachmentStages_bot_lt_top h.regular
  let : Mono j := stagePath_mono hjTop
  have hD : stdSimplex.δ (2 : Fin 3) ≫ T = j ≫ D.diagram := hT₂
  let Qleft : MovingConeFamily x (j ≫ D.diagram) := hD ▸ Q.restrict (stdSimplex.δ (2 : Fin 3))
  obtain ⟨B, hB⟩ := Qleft.extend j (stagePath_leftAnodyne hjTop) (commonRank_hasPullbacks h)
  have hShort : j ≫ curry B.cone = stdSimplex.δ (2 : Fin 3) ≫ curry Q.cone :=
    (curry_of_cone_extension (hB.trans (MovingConeFamily.cone_cast hD _))).trans
      (MovingConeFamily.curry_restrict Q _)
  let v := evalAtVertex pullbackConeApex C
  have hFirst : (stdSimplex.δ (2 : Fin 3) ≫ curry Q.cone) ≫ v ∈
      strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g} := by
    rw [← hShort, Category.assoc]
    exact h.mem_moving_tower D hTop (fun k ↦ ha k.down) B
  let Qright : MovingConeFamily x e := hT₀ ▸ Q.restrict (stdSimplex.δ (0 : Fin 3))
  have hRight : stdSimplex.δ (0 : Fin 3) ≫ curry Q.cone ≫ v ∈
      strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g} := by
    have eq : curry Qright.cone = stdSimplex.δ (0 : Fin 3) ≫ curry Q.cone :=
      (congrArg curry (MovingConeFamily.cone_cast hT₀ _)).trans (MovingConeFamily.curry_restrict Q _)
    rw [← Category.assoc, ← eq]
    exact FixedBase.equiv_mem (isStronglySaturated_strongClosure _)
      (hasInitialObject_of_admitsSmallColimits h.colimits)
      (Qright.apexEquivalence (commonRank_hasPullbacks h) he)
  have hMem : curry Punit.cone ≫ v ∈
      strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g} := by
    rw [← hLong, Category.assoc]
    exact ((isStronglySaturated_strongClosure _).twoOfThree (curry Q.cone ≫ v)).1
      (by simpa only [Category.assoc] using hFirst) hRight
  let A := curry ((coneToRightLeaf ▷ I) ≫ Punit.cone)
  let F' (k : Fin 2) : (I : SSet.{max (u + 1) w}) ⟶ (ihom I).obj C :=
    Fin.cases F (fun _ ↦ G) k
  have hRows (k : Fin 2) : stdSimplex.δ k.rev ≫ A = stdSimplex.δ (1 : Fin 2) ≫ F' k := by
    apply SSet.yonedaEquiv.injective
    apply (functionSpaceVertexEquiv (I : SSet.{max (u + 1) w}) C).symm.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, vertexCone_eq_slice, vertexCone_eq_slice,
      show A = _ from rfl, uncurry_curry, ← Category.assoc, secondSlice_whiskerRight, Category.assoc]
    have hδ : stdSimplex.δ k.rev = SSet.const (stdSimplex.obj₀Equiv.symm k) := by
      fin_cases k
      · exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.δ_zero_eq_const
    rw [hδ, hP]
    have hChart : P₀ k = arrowCoherentSquare (F' k) := by fin_cases k <;> rfl
    rw [hChart, coneToRightLeaf_square]
    rfl
  refine ⟨A, hRows 0, hRows 1, ?_, ?_⟩
  · rw [show A = _ from rfl, curry_arrowEndpoint, ← Category.assoc, edgePoint_whisker]
    change firstSlice (stdSimplex.δ (0 : Fin 2) ≫ coneToRightLeaf) I ≫ Punit.cone = _
    rw [coneToRightLeaf_leaf, firstSlice_comp]
    let l := simplicialLeftConeDiagram.app (H : SSet.{max (u + 1) w})
    have hEval := comp_evalAtVertex_firstSlice (curry Punit.cone ≫ (MonoidalClosed.pre l).app C)
      (SSet.yonedaEquiv.symm (cospanOutside.{max (u + 1) w} 0))
    rw [Equiv.apply_symm_apply, uncurry_pre_app, uncurry_curry, Category.assoc] at hEval
    have hOutside := Punit.outside 0
    change curry Punit.cone ≫ (MonoidalClosed.pre l).app C ≫ evalAtVertex (cospanOutside 0) C =
      SSet.const (SSet.yonedaEquiv (outsideTriangleSource tb)) at hOutside
    change firstSlice (SSet.yonedaEquiv.symm (cospanOutside.{max (u + 1) w} 0)) I ≫
      (l ▷ I) ≫ Punit.cone = _
    refine hEval.symm.trans (hOutside.trans ?_)
    rw [outsideTriangleSource_face, hb₂,
      (show IsCompositeTriangle (F ≫ arrowEndpoint C 1) unit (G ≫ arrowEndpoint C 1)
        from ⟨tb, hb₂, hb₀, hb₁⟩).source_eq,
      delta_one_comp_eq_const_edgeSource, SSet.yonedaEquiv_const]
  · rw [show A = _ from rfl, curry_arrowEndpoint, ← Category.assoc, edgePoint_whisker]
    change firstSlice (stdSimplex.δ (1 : Fin 2) ≫ coneToRightLeaf) I ≫ Punit.cone ∈ _
    rw [coneToRightLeaf_apex]
    have eq := comp_evalAtVertex_firstSlice (curry Punit.cone)
      (LeanFormalizations.Quasicategories.simplicialJoinInl (P : SSet.{max (u + 1) w})
        (H : SSet.{max (u + 1) w}))
    rw [uncurry_curry] at eq
    exact eq ▸ hMem

/-- HTT Proposition 6.2.1.2, with the small generating family taken from
the compact representatives of the original indexed family. -/
theorem exists_smallGeneration_pullbackStableClosure
    (hC : IsIndPresentableQuasicategory.{u,w} C)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} C)
    (hPull : HasPullbacksCommutingWithFilteredColimits.{max (u + 1) w,u} C)
    {I₀ : Type i} [Small.{u} I₀] (s : I₀ → ((I : SSet.{max (u + 1) w}) ⟶ C))
    (μ : Cardinal.{u}) :
    ∃ κ > μ, CommonCompactRank (Set.range s) κ ∧
      ∃ (J : Type u) (a : J → ((I : SSet.{max (u + 1) w}) ⟶ C)),
        (∀ j, CompactGenerators.{max (u + 1) w,u,u} κ (Set.range s) (a j)) ∧
        (∀ f, CompactGenerators.{max (u + 1) w,u,u} κ (Set.range s) f →
          ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅ HomotopyCategory.mk (arrowVertex f))) ∧
        pullbackStableClosure.{max (u + 1) w,u} (Set.range s) =
          strongClosure.{max (u + 1) w,u} (Set.range a) :=
  exists_smallGeneration_pullbackStableClosure_of_movingComparison hC hU hPull s μ
    (fun {_} h {_} a ha ↦ h.regularAttachmentMovingComparison a ha)

/-- **HTT Proposition 6.2.1.2.** Let `C` be a presentable quasicategory in which small colimits
are universal and pullbacks commute with small filtered colimits, and let `S` be a small set of
arrows of `C`. The least strongly saturated class of arrows that contains `S` and is stable
under pullbacks is generated, as a strongly saturated class, by a small set. -/
theorem isSmallGeneratedStronglySaturated_pullbackStableClosure
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} C)
    (hPull : HasPullbacksCommutingWithFilteredColimits.{max (u + 1) w,u} C)
    (S : Set ((I : SSet.{max (u + 1) w}) ⟶ C)) [Small.{u} S] :
    IsSmallGeneratedStronglySaturated.{max (u + 1) w,u}
      (pullbackStableClosure.{max (u + 1) w,u} S) := by
  have hC' := (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC
  obtain ⟨κ, -, -, J, a, ha, -, h⟩ :=
    exists_smallGeneration_pullbackStableClosure hC' hU hPull (Subtype.val : S → _) 0
  rw [Subtype.range_coe] at ha h
  have hInit := hasInitialObject_of_admitsSmallColimits hC'.2
  refine ⟨Set.range a, inferInstance, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (ha j).mem_pullbackStableClosure hInit
  · rw [h, strongClosure_eq_stronglySaturatedClosure]

end CommonRank

end

end HigherToposTheory.PullbackStableSaturation

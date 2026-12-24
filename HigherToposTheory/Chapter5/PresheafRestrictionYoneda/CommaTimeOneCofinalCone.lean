module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneStrict
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneFibration
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneRadialFace
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOne
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneFaces
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

local notation "H" => toKanHomotopyCategory
private abbrev VV := (Δ[0] : SSet.{v})
private abbrev II := (Δ[1] : SSet.{v})

section Fiberwise

variable {K S C : SSet.{v}} {j : K ⟶ S} {δ : S ⟶ C} {E : Over C}

set_option backward.isDefEq.respectTransparency false in
private def probePullback (b : Over.mk (j ≫ δ) ⟶ E) :
    Over.mk j ⟶ (Over.pullback δ).obj E := by
  refine Over.homMk (pullback.lift b.left j (Over.w b)) ?_
  exact pullback.lift_snd b.left j _

set_option backward.isDefEq.respectTransparency false in
private theorem probePullback_comp {E' : Over C} (b : Over.mk (j ≫ δ) ⟶ E) (h : E ⟶ E') :
    probePullback (b ≫ h) = probePullback b ≫ (Over.pullback δ).map h := by
  apply Over.OverMorphism.ext
  have hf : ((Over.pullback δ).map h).left ≫ pullback.fst E'.hom δ =
      pullback.fst E.hom δ ≫ h.left := pullback.lift_fst _ _ _
  have hs : ((Over.pullback δ).map h).left ≫ pullback.snd E'.hom δ =
      pullback.snd E.hom δ := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, hf]
    change (probePullback (b ≫ h)).left ≫ pullback.fst E'.hom δ =
      (probePullback b).left ≫ pullback.fst E.hom δ ≫ h.left
    rw [← Category.assoc]
    exact (pullback.lift_fst _ _ _).trans (congrArg (· ≫ h.left) (pullback.lift_fst _ _ _)).symm
  · rw [Over.comp_left, Category.assoc, hs]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem probePullback_homotopy {b c : Over.mk (j ≫ δ) ⟶ E} (h : SimplicialHomotopicOver b c) :
    SimplicialHomotopicOver (probePullback b) (probePullback c) := by
  obtain ⟨h, hh⟩ := h
  let k : K ⊗ II ⟶ pullback E.hom δ := pullback.lift h.h (fst K II ≫ j) (by
    exact hh.trans (Category.assoc _ _ _).symm)
  have hfst : k ≫ pullback.fst E.hom δ = h.h := pullback.lift_fst _ _ _
  have hsnd : k ≫ pullback.snd E.hom δ = fst K II ≫ j := pullback.lift_snd _ _ _
  refine ⟨simplicialHomotopyOfCylinder k ?_ ?_, hsnd⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hfst, h.h₀]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hsnd, ← Category.assoc, SSet.ι₀_fst K]
      exact (Category.id_comp j).trans (pullback.lift_snd _ _ _).symm
  · apply pullback.hom_ext
    · rw [Category.assoc, hfst, h.h₁]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hsnd, ← Category.assoc, SSet.ι₁_fst K]
      exact (Category.id_comp j).trans (pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem homotopic_strictFiberClass {P Q : Over S} {f g : P ⟶ Q}
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (h : SimplicialHomotopicOver f g) (v : VV ⟶ S) :
    H.map (strictFiberMap f v) = H.map (strictFiberMap g v) := by
  let : VV.KanComplex := kanComplex_standardPoint
  let : (pullback P.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hp _
  let : (pullback Q.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hq _
  obtain ⟨h', _⟩ := h.baseChange v
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨h'⟩

private theorem strictFiberClass_comp {P Q R : Over S} (f : P ⟶ Q) (g : Q ⟶ R)
    (v : VV ⟶ S) :
    H.map (strictFiberMap (f ≫ g) v) = H.map (strictFiberMap f v) ≫ H.map (strictFiberMap g v) := by
  rw [← strictFiberMap_comp, Functor.map_comp]

private theorem pointwiseClass_of_inverse {P Q : Over S} {f : P ⟶ Q}
    (h : HasSimplicialHomotopyInverseOver f) (v : VV ⟶ S) : IsIso (H.map (strictFiberMap f v)) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (pointwise_of_slice_homotopyInverse h v))

private theorem isCofinal_of_vertexFiberClass {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (h : ∀ v : VV ⟶ S, IsIso (H.map (strictFiberMap f v))) : IsCofinal f.left := by
  obtain ⟨Z, a, b, hab, _, ha, hb⟩ := factors_rightFibration_comparison f hp hq h
  have hfac : a.left ≫ b.left = f.left := congrArg Over.Hom.left hab
  rw [← hfac]
  have hc : IsCofinal a.left := isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2 ha)
  have ht : trivialKanFibrations b.left := by
    change SSet.modelCategoryQuillen.I.rlp _
    rwa [← SSet.rlp_monomorphisms]
  exact hc.comp (isCofinal_of_trivialKanFibrations ht)

end Fiberwise

variable {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f) (d : B _⦋0⦌)

private abbrev origPoint := SSet.const (X := V) (printedYonedaEvaluationVertex d)
private abbrev origBase := commaProjection f d ≫ oppositeLift f

private def origThinProbe : Over.mk (origBase (f := f) d) ⟶ thinOver (origPoint d) :=
  Over.homMk (pullback.snd (oppositeLift f) (targetOver d)) pullback.condition.symm

set_option backward.isDefEq.respectTransparency false in
private theorem origThinProbe_fatCylinder :
    fatJoinCylinder (K f d) V ≫ (fatOvercategoryHomEquiv (origPoint d) (K f d)
      ((origThinProbe (f := f) d) ≫ thinToFat (origPoint d)).left).val =
      (fst (K f d) V ▷ Δ[1]) ≫ ((pullback.snd (oppositeLift f) (targetOver d)) ▷ Δ[1]) ≫
        pointOvercategoryArrowPrism (printedYonedaEvaluationVertex d) := by
  change _ ≫ (fatOvercategoryHomEquiv (origPoint d) (K f d)
    ((origThinProbe (f := f) d).left ≫ fatOvercategoryComparison (origPoint d))).val = _
  rw [fatOvercategoryHomEquiv_comparison, fatJoinCylinder_comparison_assoc]
  rw [pointOvercategoryArrowPrism_probe]
  have h : fst (K f d) V ≫ lift (𝟙 (K f d)) (stdSimplex.isTerminalObj₀.from (K f d)) =
      𝟙 (K f d ⊗ V) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chosenTimeOne_projection_target (r : F.shape ⟶ B₁ (B := B))
    (ht : t F ≫ r = 𝟙 _) :
    targetFace F d ≫ r =
      (pullback.snd (oppositeLift f) (targetOver d) ▷ Δ[1]) ≫
        pointOvercategoryArrowPrism (printedYonedaEvaluationVertex d) := by
  change _ ≫ (_ ≫ (t F)) ≫ r = _
  simp only [Category.assoc, ht, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def alignProbe {C K : SSet.{v}} {p q : K ⟶ C} {E : Over C}
    (h : p = q) (m : Over.mk p ⟶ E) : Over.mk q ⟶ E :=
  Over.homMk m.left ((Over.w m).trans h)

set_option backward.isDefEq.respectTransparency false in
private theorem alignProbe_homotopy {C K : SSet.{v}} {p q : K ⟶ C} {E : Over C}
    (h : p = q) {m n : Over.mk p ⟶ E} (hc : SimplicialHomotopicOver m n) :
    SimplicialHomotopicOver (alignProbe h m) (alignProbe h n) := by
  obtain ⟨c, he⟩ := hc
  exact ⟨c, he.trans (congrArg (fst K II ≫ ·) h)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem alignProbe_comp {C K : SSet.{v}} {p q : K ⟶ C} {E F : Over C}
    (h : p = q) (m : Over.mk p ⟶ E) (n : E ⟶ F) :
    alignProbe h (m ≫ n) = alignProbe h m ≫ n := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chosenTimeOne_projectedFat (T : ChosenTimeOneTriangle F d)
    (r : F.shape ⟶ B₁ (B := B)) (hs : s F ≫ r = oppositeLift f) (ht : t F ≫ r = 𝟙 _)
    (hprism : (LeftExtensionCylinder.prismIn (oppositeLift f) ≫ F.fromCylinder) ≫ r =
      fst _ (Δ[1] : SSet.{u + 1}) ≫ oppositeLift f) :
    let hy : q F d ≫ r = origPoint d := by
      rw [SSet.const_comp]
      exact congrArg SSet.const (vertex_congr ht (printedYonedaEvaluationVertex d))
    let ha : a F d ≫ r = origBase (f := f) d := by
      rw [a, Category.assoc, hs]
    SimplicialHomotopicOver
      (alignProbe ha (pushFatProbe r hy (chosenFatProbe F d T)))
      (origThinProbe (f := f) d ≫ thinToFat (origPoint d)) := by
  intro hy ha
  let j := T.simplex ≫ r
  let U₀ : Over.mk (origBase (f := f) d) ⟶ fatOver (origPoint d) :=
    Over.homMk (pushFatProbe r hy (chosenFatProbe F d T)).left
      ((Over.w (pushFatProbe r hy (chosenFatProbe F d T))).trans ha)
  let U₁ := origThinProbe (f := f) d ≫ thinToFat (origPoint d)
  have h₂ : (K f d ◁ stdSimplex.δ (2 : Fin 3)) ≫ j = fst (K f d) Δ[1] ≫ origBase (f := f) d := by
    change _ ≫ T.simplex ≫ r = _
    rw [← Category.assoc, T.source]
    change (commaProjection f d ▷ Δ[1]) ≫ _ ≫ _ ≫ r = _
    rw [← Category.assoc _ F.fromCylinder r, hprism, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have hp : lift (𝟙 (K f d)) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) =
      SSet.ι₁ ≫ (K f d ◁ stdSimplex.δ (1 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rfl
  have h₀ : lift (𝟙 (K f d)) (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) ≫ j =
      stdSimplex.isTerminalObj₀.from (K f d) ≫ origPoint d := by
    rw [hp]
    change (SSet.ι₁ ≫ (K f d ◁ stdSimplex.δ (1 : Fin 3))) ≫ T.simplex ≫ r = _
    rw [← Category.assoc _ T.simplex r]
    change (SSet.ι₁ ≫ long F d T) ≫ r = _
    rw [chosenLong_one, Category.assoc, hy]
  refine fatProbe_homotopy_of_triangle (origBase (f := f) d) (origPoint d) j h₂ h₀ U₀ U₁ ?_ ?_
  · change _ ≫ (fatOvercategoryHomEquiv (origPoint d) (K f d)
      (pushFatProbe r hy (chosenFatProbe F d T)).left).val = _
    rw [pushFatProbe_eval, ← Category.assoc]
    rw [chosenFatProbe_eval, chosenFatCone_cylinder]
    simp only [facePrism, long, Category.assoc]
    rfl
  · rw [origThinProbe_fatCylinder]
    change _ = ((fst (K f d) V ▷ Δ[1]) ≫ (K f d ◁ stdSimplex.δ (0 : Fin 3))) ≫ T.simplex ≫ r
    rw [Category.assoc, ← Category.assoc _ _ r, T.target, chosenTimeOne_projection_target F d r ht]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The strict probe for the prescribed long edge is cofinal in the actual
chosen comma over the original zero shape. -/
theorem chosenTimeOne_strict_cofinal [A.Quasicategory] [B.Quasicategory]
    (T : ChosenTimeOneTriangle F d) (b : Over.mk (a F d) ⟶ thinOver (q F d))
    (hb : SimplicialHomotopicOver (b ≫ thinToFat (q F d)) (chosenFatProbe F d T)) :
    IsCofinal (chosenStrictLink F d b) := by
  obtain ⟨r, hprism, hs, ht, hr⟩ := exists_chosenTimeOne_coordinate F d
  let δ := oppositeLift f
  let q₀ := q F d
  let q₁ := origPoint d
  have hy : q₀ ≫ r = q₁ := by
    change SSet.const (X := V) (targetAt F (printedYonedaEvaluationVertex d)) ≫ r = origPoint d
    rw [SSet.const_comp]
    exact congrArg SSet.const (vertex_congr ht (printedYonedaEvaluationVertex d))
  have ha : a F d ≫ r = origBase (f := f) d := by rw [a, Category.assoc, hs]
  let h₀ := hs.trans (Category.id_comp _).symm
  let e : Over.mk (linkProjection (s F) q₀) ⟶ Over.mk (linkProjection δ q₁) :=
    Over.homMk (linkPostcomp h₀ hy) ((linkPostcomp_projection h₀ hy).trans (Category.comp_id _))
  have hei : HasSimplicialHomotopyInverseOver e := chosenTimeOne_link_inverse F d r hs ht hr
  let j : Over.mk (commaProjection f d) ⟶ Over.mk (linkProjection (s F) q₀) :=
    Over.homMk (chosenStrictLink F d b) (pullback.lift_snd ..)
  let b' := alignProbe ha (pushThinProbe r hy b)
  have hj : j ≫ e = probePullback b' := by
    apply Over.OverMorphism.ext
    apply link_hom_ext
    · change (chosenStrictLink F d b ≫ linkPostcomp h₀ hy) ≫ linkProjection δ q₁ =
        (probePullback b').left ≫ linkProjection δ q₁
      exact (Over.w (j ≫ e)).trans (Over.w (probePullback b')).symm
    · have hp : ((j.left ≫ e.left) ×ₘ 𝟙 V) =
          (j.left ×ₘ 𝟙 V) ≫ (e.left ×ₘ 𝟙 V) := by rw [prod_comp, Category.comp_id]
      change simplicialJoinBifunctor.map ((j.left ≫ e.left) ×ₘ 𝟙 V) ≫ linkEvaluation δ q₁ =
        simplicialJoinBifunctor.map ((probePullback b').left ×ₘ 𝟙 V) ≫ linkEvaluation δ q₁
      rw [hp, Functor.map_comp, Category.assoc]
      change _ ≫ simplicialJoinBifunctor.map (linkPostcomp h₀ hy ×ₘ 𝟙 V) ≫ _ = _
      rw [linkPostcomp_evaluation, ← Category.assoc]
      change (simplicialJoinBifunctor.map (chosenStrictLink F d b ×ₘ 𝟙 V) ≫ linkEvaluation (s F) (q F d)) ≫ r = _
      rw [chosenStrictLink_evaluation, linkEvaluation_on_probe]
      erw [show (probePullback b').left ≫ pullback.fst (thinOver q₁).hom δ = b'.left from pullback.lift_fst ..]
      exact (pushThinProbe_eval r hy b).symm
  let t := (Over.pullback δ).map (thinToFat q₁)
  have hti : HasSimplicialHomotopyInverseOver t := by
    have hq₀ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection q₁)
    have hq₁ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection q₁)
    obtain ⟨inv, hi₀, hi₁⟩ := ((rightFibrationPointwiseEquivalence_tfae (thinToFat q₁) hq₀ hq₁).out 1 2).1
      (fun w ↦ hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison q₁ w)
    refine ⟨(Over.pullback δ).map inv, ?_, ?_⟩
    · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, t] using hi₀.baseChange δ
    · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, t] using hi₁.baseChange δ
  let c := alignProbe ha (pushFatProbe r hy (chosenFatProbe F d T))
  have hbc : SimplicialHomotopicOver (b' ≫ thinToFat q₁) c := by
    have h := alignProbe_homotopy ha (pushFatProbe_homotopy r hy hb)
    rw [pushFatProbe_thin, alignProbe_comp] at h
    exact h
  have hcd : SimplicialHomotopicOver c (origThinProbe (f := f) d ≫ thinToFat q₁) :=
    chosenTimeOne_projectedFat F d T r hs ht hprism
  let r' := probePullback (origThinProbe (f := f) d)
  have hr' : IsIso r' := by
    let k := (originalCommaLinkIso f d).symm
    have hk : k.hom ≫ linkProjection δ q₁ = commaProjection f d :=
      pullbackSymmetry_inv_comp_snd _ _
    have he' : r' = (Over.isoMk k hk).hom := by
      apply Over.OverMorphism.ext
      rfl
    rw [he']
    infer_instance
  have hJ : rightFibrations (Over.mk (linkProjection (s F) q₀)).hom := rightFibrations_linkProjection _ _
  have hK : rightFibrations (Over.mk (commaProjection f d)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback δ (targetOver d)).flip
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hFat : rightFibrations ((Over.pullback δ).obj (fatOver q₁)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback (fatOvercategoryProjection q₁) δ)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection q₁))
  apply isCofinal_of_vertexFiberClass j hK hJ
  intro v
  have h₁ := homotopic_strictFiberClass hK hFat (probePullback_homotopy (δ := δ) hbc) v
  have h₂ := homotopic_strictFiberClass hK hFat (probePullback_homotopy (δ := δ) hcd) v
  rw [probePullback_comp, ← hj] at h₁
  rw [probePullback_comp] at h₂
  have heClass := pointwiseClass_of_inverse hei v
  have htClass := pointwiseClass_of_inverse hti v
  have hrClass : IsIso (H.map (strictFiberMap r' v)) := by
    change IsIso (H.map ((Over.pullback v).map r').left)
    infer_instance
  have hclass := h₁.trans h₂
  simp only [strictFiberClass_comp] at hclass
  have hIso : IsIso ((H.map (strictFiberMap j v) ≫ H.map (strictFiberMap e v)) ≫ H.map (strictFiberMap t v)) := by
    have hc : (H.map (strictFiberMap j v) ≫ H.map (strictFiberMap e v)) ≫ H.map (strictFiberMap t v) =
        H.map (strictFiberMap r' v) ≫ H.map (strictFiberMap t v) := hclass
    rw [hc]
    infer_instance
  let _ : IsIso (H.map (strictFiberMap j v) ≫ H.map (strictFiberMap e v)) :=
    IsIso.of_isIso_comp_right _ (H.map (strictFiberMap t v))
  exact IsIso.of_isIso_comp_right _ (H.map (strictFiberMap e v))

end
end HigherToposTheory.presheaves

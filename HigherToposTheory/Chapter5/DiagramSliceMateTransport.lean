module

public import HigherToposTheory.Chapter5.DiagramSliceLimitComparisons
import all HigherToposTheory.Chapter5.DiagramSliceLimitComparisons
import all HigherToposTheory.Chapter5.DiagramSliceAdjunction
import all HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
/-!
# Pullback transport on diagram slices

The relative slice of the given natural transformation is Cartesian.
Its associated right functor is the original family of pullback squares
at the limiting apices, transported using the limiting-cone comparisons
in HTT Lemma 5.2.5.2.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

public section
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial
universe u
namespace HigherToposTheory.DiagramSliceAdjunction
noncomputable section
open CocartesianParametrizedOvercategories (productDiagram)
open ParametrizedFatOvercategory (restrictShape)

section MateTransport

open LeanFormalizations.Quasicategories (arrowEndpoint)
open IntervalCorrespondence (intervalEdge intervalFace)
open AssociatedRelativeOvercategory (endpointIso sectionsOfFamily sectionEvaluation
  sectionEvaluation_fst sectionEvaluation_final_rlp sectionFamily sectionFamily_over
  sectionFamily_cartesian family_sectionsOfFamily)
open CocartesianParametrizedOvercategories (productEndpointSliceIso)
open SliceAdjunction (ArrowSlice)

private abbrev prodProjection {K C : SSet.{u}} (v : K ⊗ Δ[1] ⟶ C) :=
  AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram v)

private def prodJoinFiber {K C : SSet.{u}} {p q x : K ⟶ C} {b : SSet.Homotopy p q}
    (j : Fin 2) (h : intervalFace K j ≫ b.h = x) :
    simplicialOvercategory x ⟶ correspondenceFiber (prodProjection b.h) j :=
  fatOvercategoryComparison x ≫ eqToHom (congrArg fatOvercategory h.symm) ≫
    (productEndpointSliceIso b.h j).inv ≫ (endpointIso (productDiagram b.h) (lift_snd _ _) j).inv

private theorem prodJoinFiber_equivalence {K C : SSet.{u}} [C.Quasicategory]
    {p q x : K ⟶ C} {b : SSet.Homotopy p q}
    (j : Fin 2) (h : intervalFace K j ≫ b.h = x) :
    categoricalEquivalences (prodJoinFiber (b := b) j h) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatOvercategoryComparison _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.of_isIso _)))

/-- The product relative slice of a homotopy, with the original thin slices
specified at its endpoints. -/
def productJoinCorrespondence {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    (b : SSet.Homotopy p q) : IntervalCorrespondence (simplicialOvercategory p) (simplicialOvercategory q) where
  total := ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram b.h)
  projection := prodProjection b.h
  source := prodJoinFiber (b := b) 0 b.h₀
  target := prodJoinFiber (b := b) 1 b.h₁
  sourceEquivalence := prodJoinFiber_equivalence (b := b) 0 b.h₀
  targetEquivalence := prodJoinFiber_equivalence (b := b) 1 b.h₁

private theorem productJoinCorrespondence_sourceInclusion {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} (b : SSet.Homotopy p q) :
    (productJoinCorrespondence b).sourceInclusion = productSliceEndpoint (b := b) 0 b.h₀ := by
  simp only [productJoinCorrespondence, IntervalCorrespondence.sourceInclusion, prodJoinFiber,
    productSliceEndpoint, Category.assoc]

private theorem productJoinCorrespondence_targetInclusion {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} (b : SSet.Homotopy p q) :
    (productJoinCorrespondence b).targetInclusion = productSliceEndpoint (b := b) 1 b.h₁ := by
  simp only [productJoinCorrespondence, IntervalCorrespondence.targetInclusion, prodJoinFiber,
    productSliceEndpoint, Category.assoc]

private abbrev apexArrowProjection {C : SSet.{u}} (e : Δ[1] ⟶ C) := pullback.snd (arrowEndpoint C 1) e

private def apexArrowFiberIso {C : SSet.{u}} (e : Δ[1] ⟶ C) (j : Fin 2) :
    correspondenceFiber (apexArrowProjection e) j ≅ ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ e) :=
  ((IsPullback.of_hasPullback (apexArrowProjection e) (SSet.const (stdSimplex.obj₀Equiv.symm j))).paste_horiz
    (IsPullback.of_hasPullback (arrowEndpoint C 1) e)).isoPullback

@[reassoc]
private theorem apexArrowFiberIso_fst {C : SSet.{u}} (e : Δ[1] ⟶ C) (j : Fin 2) :
    (apexArrowFiberIso e j).hom ≫ pullback.fst _ _ =
      pullback.fst (apexArrowProjection e) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        pullback.fst (arrowEndpoint C 1) e :=
  IsPullback.isoPullback_hom_fst ..

private def PullbackAlong.sourceArrowComparison {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    simplicialOvercategory p ⟶ ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ B.limits.apexEdge) :=
  B.sourceComparison.functor ≫ eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 0).symm)

private def PullbackAlong.targetArrowComparison {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    simplicialOvercategory q ⟶ ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ B.limits.apexEdge) :=
  B.targetComparison.functor ≫ eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 1).symm)

private theorem PullbackAlong.arrowComparison {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    AreHomotopic (B.functor ≫ B.sourceArrowComparison) (B.targetArrowComparison ≫ B.arrowPullback) := by
  have h := B.comparison.comp_right (eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 0).symm))
  have h' := (eqToIso (congrArg ArrowSlice (B.limits.endpoint_apex 0))).hom_inv_id
  change eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 0)) ≫
    eqToHom (congrArg ArrowSlice (B.limits.endpoint_apex 0).symm) = 𝟙 _ at h'
  simpa only [sourceArrowComparison, targetArrowComparison, Category.assoc, h', Category.comp_id] using h

private def PullbackAlong.apexArrowComparison {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram B.limits.cylinder) ⟶
      pullback (arrowEndpoint C 1) B.limits.apexEdge :=
  B.limits.apexSliceComparison ≫ (apexPointArrowIso B.limits.apexEdge).hom

private theorem PullbackAlong.sourceEndpointLift_arrow {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.sourceEndpointLift ≫ B.apexArrowComparison ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge =
      B.sourceArrowComparison ≫ pullback.fst _ _ := by
  unfold apexArrowComparison sourceArrowComparison
  rw [Category.assoc, Category.assoc]
  exact B.sourceEndpointLift_apex

private theorem PullbackAlong.targetEndpointLift_arrow {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.targetEndpointLift ≫ B.apexArrowComparison ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge =
      B.targetArrowComparison ≫ pullback.fst _ _ := by
  unfold apexArrowComparison targetArrowComparison
  rw [Category.assoc, Category.assoc]
  exact B.targetEndpointLift_apex

@[reassoc]
private theorem PullbackAlong.apexArrowComparison_over {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.apexArrowComparison ≫ apexArrowProjection B.limits.apexEdge = prodProjection B.limits.cylinder := by
  rw [apexArrowComparison, Category.assoc, apexPointArrowIso_over, B.limits.apexSliceComparison_over]

private theorem PullbackAlong.apexArrowComparison_equivalence {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    categoricalEquivalences B.apexArrowComparison :=
  categoricalEquivalences.comp_mem _ _ B.limits.categoricalEquivalences_apexSliceComparison
    (categoricalEquivalences.of_isIso _)

private theorem productThinEndpoint_over {K C : SSet.{u}} (v : K ⊗ Δ[1] ⟶ C) (j : Fin 2) :
    productThinEndpoint v j ≫ prodProjection v = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
  rw [productThinEndpoint, Category.assoc, Category.assoc, Category.assoc, pullback.condition]
  simp only [SSet.comp_const]

private theorem PullbackAlong.sourceEndpointLift_over {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.sourceEndpointLift ≫ prodProjection B.limits.cylinder =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  rw [sourceEndpointLift, Category.assoc, productThinEndpoint_over, SSet.comp_const]

private theorem PullbackAlong.targetEndpointLift_over {K C : SSet.{u}} {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (B : PullbackAlong b) :
    B.targetEndpointLift ≫ prodProjection B.limits.cylinder =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  rw [targetEndpointLift, Category.assoc, productThinEndpoint_over, SSet.comp_const]

private theorem areHomotopic_cancel_equivalence {T X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {u v : T ⟶ X} (e : X ⟶ Y) (he : categoricalEquivalences e)
    (h : AreHomotopic (u ≫ e) (v ≫ e)) : AreHomotopic u v := by
  obtain ⟨r, hr, _⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heq := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  exact ((heq.comp_left u).symm.trans (by
    simpa only [Category.assoc, Category.comp_id] using h.comp_right r)).trans
      (by simpa only [Category.comp_id] using heq.comp_left v)

private def endpointLiftFiber {T X : SSet.{u}} {p : X ⟶ Δ[1]} (j : Fin 2)
    (u : T ⟶ X) (h : u ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
    T ⟶ correspondenceFiber p j :=
  pullback.lift u (stdSimplex.isTerminalObj₀.from T) (h.trans (SSet.comp_const _ _).symm)

@[reassoc]
private theorem endpointLiftFiber_fst {T X : SSet.{u}} {p : X ⟶ Δ[1]} (j : Fin 2)
    (u : T ⟶ X) (h : u ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
    endpointLiftFiber j u h ≫ pullback.fst _ _ = u := pullback.lift_fst ..

@[reassoc]
private theorem sectionsOfFamily_eval_fst {T X : SSet.{u}} {p : X ⟶ Δ[1]}
    (hp : IsCartesianFibration p) (f : T ⊗ Δ[1] ⟶ X)
    (hf : f ≫ p = snd T Δ[1]) (hc : ∀ x, IsCartesianEdge p (intervalEdge x ≫ f)) (j : Fin 2) :
    (sectionsOfFamily hp f hf hc ≫ sectionEvaluation hp j) ≫ pullback.fst _ _ = intervalFace T j ≫ f := by
  rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily]

private theorem sectionsOfFamily_eval_map {T X Y : SSet.{u}} {p : X ⟶ Δ[1]} {q : Y ⟶ Δ[1]}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) (g : X ⟶ Y) (hg : g ≫ q = p)
    (f : T ⊗ Δ[1] ⟶ X) (hf : f ≫ p = snd T Δ[1]) (hc : ∀ x, IsCartesianEdge p (intervalEdge x ≫ f))
    (hf' : (f ≫ g) ≫ q = snd T Δ[1]) (hc' : ∀ x, IsCartesianEdge q (intervalEdge x ≫ (f ≫ g)))
    (j : Fin 2) :
    sectionsOfFamily hq (f ≫ g) hf' hc' ≫ sectionEvaluation hq j =
      (sectionsOfFamily hp f hf hc ≫ sectionEvaluation hp j) ≫
        baseChangeMap hg (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  apply pullback.hom_ext
  · rw [sectionsOfFamily_eval_fst, Category.assoc, baseChangeMap_fst, ← Category.assoc]
    exact congrArg (· ≫ g) (sectionsOfFamily_eval_fst hp f hf hc j).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem cartesianFamily_map {T X Y : SSet.{u}} {p : X ⟶ Δ[1]} {q : Y ⟶ Δ[1]}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) (g : X ⟶ Y) (hg : g ≫ q = p)
    (he : categoricalEquivalences g) (f : T ⊗ Δ[1] ⟶ X)
    (hc : ∀ x, IsCartesianEdge p (intervalEdge x ≫ f)) (x : T _⦋0⦌) :
    IsCartesianEdge q (intervalEdge x ≫ (f ≫ g)) := by
  rw [← Category.assoc]
  exact (CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over g q
    hq.categoricalFibrations_of_arbitrary_base (hg.symm ▸ hp.categoricalFibrations_of_arbitrary_base) he _).1
    (hg.symm ▸ hc x)

private theorem PullbackAlong.arrowFamilyHomotopy {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} {b : SSet.Homotopy p q} (B : PullbackAlong b)
    (hp : IsCartesianFibration (apexArrowProjection B.limits.apexEdge))
    (f : simplicialOvercategory q ⊗ Δ[1] ⟶ pullback (arrowEndpoint C 1) B.limits.apexEdge)
    (hf : f ≫ apexArrowProjection B.limits.apexEdge = snd _ Δ[1])
    (hfc : ∀ x, IsCartesianEdge (apexArrowProjection B.limits.apexEdge) (intervalEdge x ≫ f))
    (he : intervalFace _ 1 ≫ f ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge =
      B.targetArrowComparison ≫ pullback.fst _ _)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    AreHomotopic
      ((sectionsOfFamily hp f hf hfc ≫ sectionEvaluation hp 0) ≫ (apexArrowFiberIso B.limits.apexEdge 0).hom)
      (B.targetArrowComparison ≫ B.arrowPullback) := by
  let r := apexArrowProjection B.limits.apexEdge
  let t := B.targetArrowComparison
  let g := (t ▷ Δ[1]) ≫ B.apexArrowCylinder
  have hg : g ≫ r = snd _ Δ[1] := by
    rw [show g = _ from rfl, Category.assoc, PullbackAlong.apexArrowCylinder, pullback.lift_snd, whiskerRight_snd]
  have hgc (x : (simplicialOvercategory q) _⦋0⦌) : IsCartesianEdge r (intervalEdge x ≫ g) := by
    have hE : intervalEdge x ≫ (t ▷ Δ[1]) = intervalEdge (t.app _ x) := by
      rw [intervalEdge, lift_whiskerRight]
      exact congrArg (fun v ↦ lift v (𝟙 (Δ[1] : SSet.{u}))) (SSet.const_comp x t)
    change IsCartesianEdge r (intervalEdge x ≫ (t ▷ Δ[1]) ≫ B.apexArrowCylinder)
    rw [← Category.assoc, hE]
    exact B.apexArrowCylinder_cartesian hPB _
  have hFace (j : Fin 2) : intervalFace _ j ≫ g = t ≫ intervalFace _ j ≫ B.apexArrowCylinder :=
    face_whiskerRight_assoc t j B.apexArrowCylinder
  have ht : intervalFace _ 1 ≫ f = intervalFace _ 1 ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, he, hFace 1]
      exact (congrArg (t ≫ ·) B.apexArrowCylinder_target).symm
    · change (intervalFace _ 1 ≫ f) ≫ r = (intervalFace _ 1 ≫ g) ≫ r
      rw [Category.assoc, hf, Category.assoc, hg]
  let J := apexArrowFiberIso B.limits.apexEdge 0
  have hArrow : IsCartesianFibration (arrowEndpoint C 1) := isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB
  let c : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ B.limits.apexEdge
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c) hArrow).innerFibration
  let : (ArrowSlice c).Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) c)
  have hUniq := SliceAdjunction.alongFamily_homotopic hp f g hf hg hfc hgc ht J.hom
  have hG : (sectionsOfFamily hp g hg hgc ≫ sectionEvaluation hp 0) ≫ J.hom =
      t ≫ B.arrowPullback := by
    apply pullback.hom_ext
    · change (_ ≫ J.hom) ≫ pullback.fst _ _ = _
      rw [Category.assoc, apexArrowFiberIso_fst, ← Category.assoc, sectionsOfFamily_eval_fst]
      rw [hFace 0]
      exact congrArg (t ≫ ·) B.apexArrowCylinder_source
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [Category.assoc] at hG
  simpa only [Category.assoc, hG] using hUniq

private theorem PullbackAlong.compareFamily_source {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} {b : SSet.Homotopy p q} (B : PullbackAlong b)
    (hr : IsCartesianFibration (prodProjection B.limits.cylinder))
    (F : simplicialOvercategory q ⊗ Δ[1] ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram B.limits.cylinder))
    (hF : F ≫ prodProjection B.limits.cylinder = snd _ Δ[1])
    (hFc : ∀ x, IsCartesianEdge (prodProjection B.limits.cylinder) (intervalEdge x ≫ F))
    (hF1 : intervalFace _ 1 ≫ F = B.targetEndpointLift)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    AreHomotopic (B.functor ≫ endpointLiftFiber 0 B.sourceEndpointLift B.sourceEndpointLift_over)
      (sectionsOfFamily hr F hF hFc ≫ sectionEvaluation hr 0) := by
  let a := apexArrowProjection B.limits.apexEdge
  let v := B.apexArrowComparison
  let l0 := endpointLiftFiber 0 B.sourceEndpointLift B.sourceEndpointLift_over
  have hv := B.apexArrowComparison_over
  have hV := B.apexArrowComparison_equivalence
  have hA : IsCartesianFibration a :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) B.limits.apexEdge)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB)
  let FA := F ≫ v
  have hFA : FA ≫ a = snd _ Δ[1] := by rw [show FA = _ from rfl, Category.assoc, hv, hF]
  have hFAc := cartesianFamily_map hr hA v hv hV F hFc
  let kA := baseChangeMap hv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let J := apexArrowFiberIso B.limits.apexEdge 0
  have hFA1 : intervalFace _ 1 ≫ FA ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge =
      B.targetArrowComparison ≫ pullback.fst _ _ := by
    calc
      _ = (intervalFace _ 1 ≫ F) ≫ v ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge := by
        simp only [FA, Category.assoc]
      _ = B.targetEndpointLift ≫ v ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge :=
        congrArg (fun x ↦ x ≫ v ≫ pullback.fst (arrowEndpoint C 1) B.limits.apexEdge) hF1
      _ = _ := B.targetEndpointLift_arrow
  have hHom := B.arrowFamilyHomotopy hA FA hFA hFAc hFA1 hPB
  have hEvalA := sectionsOfFamily_eval_map hr hA v hv F hF hFc hFA hFAc 0
  change AreHomotopic ((sectionsOfFamily hA FA hFA hFAc ≫ sectionEvaluation hA 0) ≫ J.hom) _ at hHom
  rw [hEvalA] at hHom
  have hl0 : (l0 ≫ kA) ≫ J.hom = B.sourceArrowComparison := by
    apply pullback.hom_ext
    · rw [Category.assoc, apexArrowFiberIso_fst, ← Category.assoc, Category.assoc l0,
        baseChangeMap_fst, ← Category.assoc l0, endpointLiftFiber_fst, Category.assoc]
      exact B.sourceEndpointLift_arrow
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : (correspondenceFiber (prodProjection B.limits.cylinder) 0).Quasicategory := by
    let t : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
    let r := prodProjection B.limits.cylinder
    let : InnerFibration (pullback.snd r t) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback r t) hr).innerFibration
    exact quasicategory_of_innerFibration (pullback.snd r t)
  let : (ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ B.limits.apexEdge)).Quasicategory := by
    let c : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ B.limits.apexEdge
    let : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c)
        (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB)).innerFibration
    exact quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) c)
  have hkA : categoricalEquivalences kA :=
    categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hr.categoricalFibrations_of_arbitrary_base hA.categoricalFibrations_of_arbitrary_base hv hV _
  change AreHomotopic (B.functor ≫ l0) _
  apply areHomotopic_cancel_equivalence (kA ≫ J.hom)
    (categoricalEquivalences.comp_mem _ _ hkA (categoricalEquivalences.of_isIso _))
  change AreHomotopic ((B.functor ≫ l0) ≫ kA ≫ J.hom)
    ((sectionsOfFamily hr F hF hFc ≫ sectionEvaluation hr 0) ≫ kA ≫ J.hom)
  have hlB : (B.functor ≫ l0) ≫ kA ≫ J.hom = B.functor ≫ B.sourceArrowComparison := by
    calc
      _ = B.functor ≫ ((l0 ≫ kA) ≫ J.hom) := by simp only [Category.assoc]
      _ = _ := congrArg (B.functor ≫ ·) hl0
  rw [hlB]
  simpa only [Category.assoc] using B.arrowComparison.trans hHom.symm

/-- The Cartesian transport on the original mate parameter is the pullback
along the specified natural transformation. -/
theorem PullbackAlong.isAssociatedRight_product {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} {b : SSet.Homotopy p q} (B : PullbackAlong b)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    (productJoinCorrespondence b).IsAssociatedRight B.functor := by
  let M := productJoinCorrespondence b
  let r := prodProjection B.limits.cylinder
  let a := apexArrowProjection B.limits.apexEdge
  let u := B.limits.diagramSliceComparison
  let v := B.apexArrowComparison
  have hu : u ≫ M.projection = r := B.limits.diagramSliceComparison_over
  have hv : v ≫ a = r := B.apexArrowComparison_over
  have hM : IsCartesianFibration M.projection := B.limits.isCartesianFibration_productDiagram hPB
  have hA : IsCartesianFibration a :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) B.limits.apexEdge)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB)
  let hV := B.apexArrowComparison_equivalence
  have hr : IsCartesianFibration r := by
    have H := (CocartesianParametrizedOvercategories.isCocartesianFibration_projection
      (CocartesianParametrizedOvercategories.isCocartesianFibration_productProjection C Δ[1])
      (productDiagram B.limits.cylinder) (lift_snd _ _)).1
    exact hv ▸ (CartesianIntervalCorrespondence.isCartesianFibration_iff_of_equivalence_over v a
      hA.categoricalFibrations_of_arbitrary_base (hv.symm ▸ H.categoricalFibrations) hV).2 hA
  let l1 := endpointLiftFiber 1 B.targetEndpointLift B.targetEndpointLift_over
  obtain ⟨σ, hσ⟩ := exists_section_of_rlp_monomorphisms (sectionEvaluation_final_rlp hr)
  let S := l1 ≫ σ
  let F := sectionFamily hr S
  let s0 := S ≫ sectionEvaluation hr 0
  have hF := sectionFamily_over hr S
  have hFc := sectionFamily_cartesian hr S
  have hF1 : intervalFace _ 1 ≫ F = B.targetEndpointLift := by
    rw [← sectionEvaluation_fst]
    change (l1 ≫ σ) ≫ sectionEvaluation hr 1 ≫ pullback.fst _ _ = _
    rw [Category.assoc, reassoc_of% hσ]
    exact endpointLiftFiber_fst 1 _ _
  have s0eq : sectionsOfFamily hr F hF hFc ≫ sectionEvaluation hr 0 = s0 := by
    apply pullback.hom_ext
    · rw [sectionsOfFamily_eval_fst, Category.assoc, sectionEvaluation_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have heq := B.compareFamily_source hr F hF hFc hF1 hPB
  rw [s0eq] at heq
  let FM := F ≫ u
  have hFM : FM ≫ M.projection = snd _ Δ[1] := by rw [show FM = _ from rfl, Category.assoc, hu, hF]
  have hFMc := cartesianFamily_map hr hM u hu B.limits.categoricalEquivalences_diagramSliceComparison F hFc
  let SM := sectionsOfFamily hM FM hFM hFMc
  let kM := baseChangeMap hu (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  have hSM0 : SM ≫ sectionEvaluation hM 0 = s0 ≫ kM := by
    change sectionsOfFamily hM FM hFM hFMc ≫ sectionEvaluation hM 0 = _
    rw [sectionsOfFamily_eval_map hr hM u hu F hF hFc hFM hFMc, s0eq]
  let l0 := endpointLiftFiber 0 B.sourceEndpointLift B.sourceEndpointLift_over
  have hlM : l0 ≫ kM = M.source := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, endpointLiftFiber_fst,
        B.sourceEndpointLift_diagram]
      exact (productJoinCorrespondence_sourceInclusion b).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hSM1 : SM ≫ sectionEvaluation hM 1 = M.target := by
    apply pullback.hom_ext
    · change (sectionsOfFamily hM FM hFM hFMc ≫ sectionEvaluation hM 1) ≫ pullback.fst _ _ = _
      rw [sectionsOfFamily_eval_fst, show FM = _ from rfl, ← Category.assoc,
        hF1, B.targetEndpointLift_diagram]
      exact (productJoinCorrespondence_targetInclusion b).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  apply M.isAssociatedRight_of_homotopic_source hM SM hSM1
  rw [hSM0, ← hlM, ← Category.assoc]
  exact heq.comp_right kM

end MateTransport

end
end HigherToposTheory.DiagramSliceAdjunction

module

public import HigherToposTheory.Chapter6.SlicePullbackComparison
public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
public import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-!
# Yoneda density in the pullback comparison

The original Yoneda density cone of the domain of an arrow lifts over its
codomain, with that arrow at the cone point. The two functors in the slice
pullback comparison carry the lift to colimit cones. This is the detection
step of HTT Proposition 6.1.5.2 (April 2017, printed pp. 562–563).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoint_postcomp curry_arrowEndpoint rightFibrations
   rightAnodyneExtensions_simplicialJoinInr_point)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open IntervalCorrespondence (intervalFace intervalEdge)
open PointwiseKanExtension (relativeLink linkProjection linkEvaluation linkEvaluation_inl linkEvaluation_inr)

/-- A cone in the base lifts to the literal slice with any prescribed arrow at
its apex. The source diagram of the lift is the entire prescribed cone. -/
theorem exists_fixedTargetArrowFiber_cone {C K : SSet.{v}} [C.Quasicategory]
    (z : (Δ[0] : SSet.{v}) ⟶ C) (b : (Δ[0] : SSet.{v}) ⟶ fixedTargetArrowFiber z)
    (q : simplicialRightCone K ⟶ C)
    (hb : b ≫ fixedTargetSource z = simplicialRightConePoint.app K ≫ q) :
    ∃ Q : simplicialRightCone K ⟶ fixedTargetArrowFiber z,
      simplicialRightConePoint.app K ≫ Q = b ∧ Q ≫ fixedTargetSource z = q := by
  let e := fatOvercategoryFixedTargetIso z
  have hp : rightFibrations (fatOvercategoryProjection z) :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection z)
  have hProj : rightFibrations (fixedTargetSource z) := by
    have h : fixedTargetSource z = e.inv ≫ fatOvercategoryProjection z := by
      rw [← fatOvercategoryFixedTargetIso_hom_source z, Iso.inv_hom_id_assoc]
    rw [h]
    exact rightFibrations.comp_mem _ _ (rightFibrations.of_isIso _) hp
  let sq : CommSq b (simplicialRightConePoint.app K) (fixedTargetSource z) q := ⟨hb⟩
  have : HasLiftingProperty (simplicialRightConePoint.app K) (fixedTargetSource z) :=
    rightAnodyneExtensions_simplicialJoinInr_point K _ hProj
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

@[reassoc]
theorem arrowEndpointSliceMap_source {C D : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ C)
    (F : C ⟶ D) (i : Fin 2) :
    arrowEndpointSliceMap f F i ≫ fixedTargetSource (edgeEndpointPoint (f ≫ F) i) =
      fixedTargetSource (edgeEndpointPoint f i) ≫ F := by
  rw [← Category.assoc, arrowEndpointSliceMap_fst, Category.assoc, arrowEndpoint_postcomp,
    ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem isColimitDiagram_comp_arrowEndpointSliceMap {C D K : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] (f : (Δ[1] : SSet.{v}) ⟶ C) (F : C ⟶ D) (i : Fin 2)
    (hC : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hF : ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    {q : simplicialRightCone K ⟶ fixedTargetArrowFiber (edgeEndpointPoint f i)}
    (hq : IsColimitDiagram q) : IsColimitDiagram (q ≫ arrowEndpointSliceMap f F i) := by
  apply isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource
  rw [Category.assoc, arrowEndpointSliceMap_source, ← Category.assoc]
  exact hF _ ((isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource _ q hC).1 hq)

set_option backward.isDefEq.respectTransparency false in
/-- The component of a transformation at a colimit cone point is an equivalence
if both endpoint cones are colimits and all its base components are equivalences. -/
theorem isIso_intervalComponent_at_colimitCone {A K D : SSet.{v}} [D.Quasicategory]
    (q : simplicialRightCone K ⟶ A) (T : A ⊗ (Δ[1] : SSet.{v}) ⟶ D)
    (h₀ : IsColimitDiagram (q ≫ intervalFace A 0 ≫ T))
    (h₁ : IsColimitDiagram (q ≫ intervalFace A 1 ≫ T))
    (h : ∀ x : K _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (intervalEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ≫ T))))) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (intervalEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) ≫ T)))) := by
  let J := simplicialRightCone K
  let S : (Δ[1] : SSet.{v}) ⊗ J ⟶ D := (Δ[1] ◁ q) ≫ (β_ (Δ[1] : SSet.{v}) A).hom ≫ T
  let α := curry S
  have hEnd (i : Fin 2) : α ≫ arrowEndpoint D i = q ≫ intervalFace A i ≫ T := by
    dsimp only [α, S]
    rw [curry_arrowEndpoint]
    have hc : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 J) ≫
        (Δ[1] ◁ q) ≫ (β_ (Δ[1] : SSet.{v}) A).hom = q ≫ intervalFace A i := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    exact (reassoc_of% hc) T
  have hComp (a : (Δ[0] : SSet.{v}) ⟶ J) :
      (arrowVertexEdge (SSet.yonedaEquiv (a ≫ α))).edge =
        SSet.yonedaEquiv (intervalEdge (SSet.yonedaEquiv (a ≫ q)) ≫ T) := by
    rw [arrowVertexEdge_edge_eq, show a ≫ α = curry ((Δ[1] ◁ a) ≫ S) from (curry_natural_left _ _).symm,
      arrowVertexEquiv_yonedaEquiv_curry]
    dsimp only [S]
    have hc : lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (Δ[1] ◁ a) ≫ (Δ[1] ◁ q) ≫ (β_ (Δ[1] : SSet.{v}) A).hom =
        intervalEdge (SSet.yonedaEquiv (a ≫ q)) := by
      rw [← Category.assoc (Δ[1] ◁ a), ← MonoidalCategory.whiskerLeft_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, braiding_hom_fst, whiskerLeft_snd, lift_snd_assoc, lift_fst]
        have ha : a ≫ q = SSet.const (SSet.yonedaEquiv (a ≫ q)) := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        exact (congrArg (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·) ha).trans (SSet.comp_const _ _)
      · simp
    have hEq := (reassoc_of% hc) T
    exact congrArg SSet.yonedaEquiv (by simpa only [Category.assoc] using hEq)
  have hAt (a : (Δ[0] : SSet.{v}) ⟶ J) :
      IsIso (HomotopyCategory.homMk (arrowVertexEdge (SSet.yonedaEquiv (a ≫ α)))) ↔
        IsIso (HomotopyCategory.homMk
          (Edge.mk' (SSet.yonedaEquiv (intervalEdge (SSet.yonedaEquiv (a ≫ q)) ≫ T)))) := by
    have hh : (arrowVertexEdge (SSet.yonedaEquiv (a ≫ α))).edge =
        (Edge.mk' (SSet.yonedaEquiv (intervalEdge (SSet.yonedaEquiv (a ≫ q)) ≫ T))).edge :=
      (hComp a).trans (Edge.mk'_edge _).symm
    exact ⟨isIso_homMk_of_edge_eq _ _ hh, isIso_homMk_of_edge_eq _ _ hh.symm⟩
  apply (hAt (simplicialRightConePoint.app K)).1
  apply isIso_apex_of_isColimitDiagram α ((hEnd 0).symm ▸ h₀) ((hEnd 1).symm ▸ h₁)
  intro x
  have hx (g : J ⟶ A) :
      SSet.yonedaEquiv ((SSet.yonedaEquiv.symm x ≫ simplicialRightConeDiagram.app K) ≫ g) =
        (simplicialRightConeDiagram.app K ≫ g).app (op ⦋0⦌) x := by
    rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hbase := h x
  rw [← hx q] at hbase
  have h' := (hAt (SSet.yonedaEquiv.symm x ≫ simplicialRightConeDiagram.app K)).2 hbase
  rwa [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'

/-- Every vertex has its literal comma colimit cone at the specified bound. -/
@[expose] def HasSmallDensityCones {B C : SSet.{v}} (j : B ⟶ C) : Prop :=
  ∀ x : C _⦋0⦌, FunctorToTypes.Small.{u} (relativeLink j (SSet.const (X := Δ[0]) x)) ∧
    IsColimitDiagram (linkEvaluation j (SSet.const (X := Δ[0]) x))

/-- The original printed Yoneda density cones have the original smallness bound. -/
theorem hasSmallDensityCones_printedYoneda (A : SSet.{u}) :
    HasSmallDensityCones.{u,u+1} (printedYonedaEmbedding A) :=
  fun x ↦ ⟨printedYonedaDensityIndex_degreewiseSmall A x, isColimitDiagram_printedYonedaDensityCone A x⟩

/-- The ambient Yoneda density cones retain the original smallness bound. -/
theorem hasSmallDensityCones_ambientYoneda (A : SSet.{u}) :
    HasSmallDensityCones.{u,max (u+1) v} (PresheafAmbient.yoneda.{u,v} A) :=
  fun x ↦ ⟨PresheafAmbient.densityIndex_small A x, PresheafAmbient.isColimitDiagram_densityCone A x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equivalence of a comparison between small-colimit-preserving functors on a
literal presheaf slice is detected on the objects whose domains are representable.
The detection uses the original small Yoneda density cone at each domain. -/
theorem isIso_intervalComponent_of_smallDensityCones {B C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (j : B ⟶ C)
    (hJ : HasSmallDensityCones.{u,v} j) (z : (Δ[0] : SSet.{v}) ⟶ C)
    (T : fixedTargetArrowFiber z ⊗ (Δ[1] : SSet.{v}) ⟶ D)
    (hT : ∀ i : Fin 2, PresheafAmbient.PreservesSmallColimits.{u,v}
      (intervalFace (fixedTargetArrowFiber z) i ≫ T))
    (hRep : ∀ x : (fixedTargetArrowFiber z) _⦋0⦌,
      (fixedTargetSource z).app (op ⦋0⦌) x ∈ Set.range (j.app (op ⦋0⦌)) →
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ T))))) :
    ∀ x : (fixedTargetArrowFiber z) _⦋0⦌,
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ T)))) := by
  intro x
  let b : (Δ[0] : SSet.{v}) ⟶ fixedTargetArrowFiber z := SSet.yonedaEquiv.symm x
  let X := (fixedTargetSource z).app (op ⦋0⦌) x
  let K := relativeLink j (SSet.const (X := Δ[0]) X)
  let c : simplicialRightCone K ⟶ C := linkEvaluation j (SSet.const (X := Δ[0]) X)
  obtain ⟨hK, hc⟩ := hJ X
  have hb : b ≫ fixedTargetSource z = simplicialRightConePoint.app K ≫ c := by
    have hA : simplicialRightConePoint.app K ≫ c = SSet.const X := linkEvaluation_inr _ _
    rw [hA, ← SSet.yonedaEquiv_symm_zero]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨q, hApex, hq⟩ := exists_fixedTargetArrowFiber_cone (K := K) z b c hb
  have hCol := isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource z q
    (hq.symm ▸ hc)
  let : FunctorToTypes.Small.{u} K := hK
  have hLast := isIso_intervalComponent_at_colimitCone q T
    (by rw [← Category.assoc q]; exact hT 0 q hCol)
    (by rw [← Category.assoc q]; exact hT 1 q hCol) (fun k ↦ hRep _ (by
      refine ⟨(linkProjection j (SSet.const X)).app (op ⦋0⦌) k, ?_⟩
      change (linkProjection j (SSet.const X) ≫ j).app (op ⦋0⦌) k =
        ((simplicialRightConeDiagram.app K ≫ q) ≫ fixedTargetSource z).app (op ⦋0⦌) k
      have hBase : simplicialRightConeDiagram.app K ≫ c = linkProjection j (SSet.const X) ≫ j :=
        linkEvaluation_inl _ _
      rw [Category.assoc, hq, hBase]
      rfl))
  rwa [hApex, Equiv.apply_symm_apply] at hLast

set_option backward.isDefEq.respectTransparency false in
/-- Equivalence of a comparison between small-colimit-preserving functors on a
literal presheaf slice is detected on the objects whose domains are representable.
The detection uses the original small Yoneda density cone at each domain. -/
theorem isIso_intervalComponent_of_printedYonedaDensity {A : SSet.{u}} {D : SSet.{u + 1}}
    [D.Quasicategory] (z : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A)
    (T : fixedTargetArrowFiber z ⊗ (Δ[1] : SSet.{u+1}) ⟶ D)
    (hT : ∀ i : Fin 2, PresheafAmbient.PreservesSmallColimits.{u,u+1}
      (intervalFace (fixedTargetArrowFiber z) i ≫ T))
    (hRep : ∀ x : (fixedTargetArrowFiber z) _⦋0⦌,
      (fixedTargetSource z).app (op ⦋0⦌) x ∈ Set.range ((printedYonedaEmbedding A).app (op ⦋0⦌)) →
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ T))))) :
    ∀ x : (fixedTargetArrowFiber z) _⦋0⦌,
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ T)))) :=
  isIso_intervalComponent_of_smallDensityCones (printedYonedaEmbedding A)
    (hasSmallDensityCones_printedYoneda A) z T hT hRep

/-- The domain of the terminal arrow of a square, i.e. the source of the leg
opposite its projection under arrow target evaluation. -/
@[expose] def pullbackOtherLegSource {C : SSet.{v}}
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e ≫ arrowEndpoint C 0)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackOtherLegSource_component {C : SSet.{v}} {f : (Δ[1] : SSet.{v}) ⟶ C}
    {g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 0)}
    (G : (arrowPullbackCorrespondence f).Cylinder
      (g ≫ (arrowPullbackCorrespondence f).sourceInclusion) (arrowPullbackCorrespondence f).targetInclusion)
    (x : (fixedTargetArrowFiber (edgeEndpointPoint f 1)) _⦋0⦌) :
    pullbackOtherLegSource (intervalEdge x ≫ G.hom ≫ pullback.fst (arrowEndpoint C 1) f) =
      (fixedTargetSource (edgeEndpointPoint f 1)).app (op ⦋0⦌) x := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ intervalEdge x =
      SSet.const (X := (Δ[0] : SSet.{v})) x ≫ intervalFace _ 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, SSet.comp_const, Category.comp_id]
    · simp only [Category.assoc, lift_snd, SSet.comp_const, Category.comp_id]
      change stdSimplex.δ 0 = edgeEndpointPoint (𝟙 (Δ[1] : SSet.{v})) 1
      rw [edgeEndpointPoint_one, Category.comp_id]
  have ht : stdSimplex.δ 0 ≫ (intervalEdge x ≫ G.hom) =
      SSet.const x ≫ (arrowPullbackCorrespondence f).targetInclusion := by
    rw [← Category.assoc, h, Category.assoc, G.atTarget]
  have hh : stdSimplex.δ 0 ≫ (intervalEdge x ≫ G.hom ≫ pullback.fst (arrowEndpoint C 1) f) ≫
      arrowEndpoint C 0 = SSet.const x ≫ fixedTargetSource (edgeEndpointPoint f 1) := by
    calc
      _ = (SSet.const x ≫ (arrowPullbackCorrespondence f).targetInclusion) ≫
          pullback.fst (arrowEndpoint C 1) f ≫ arrowEndpoint C 0 := by
        have h' := congrArg (· ≫ pullback.fst (arrowEndpoint C 1) f ≫ arrowEndpoint C 0) ht
        simpa only [Category.assoc] using h'
      _ = _ := by
        rw [Category.assoc, ← Category.assoc ((arrowPullbackCorrespondence f).targetInclusion),
          arrowPullback_target_fst]
  rw [pullbackOtherLegSource, hh, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
/-- The first detection in Proposition 6.1.5.2. For the literal edge `f`,
preservation of its pullbacks can be checked against arrows whose domain is
representable. The conclusion concerns the image of the supplied entire square. -/
theorem isLimitDiagram_pullbackAlong_of_smallDensityCones {B C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,v} C)
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,v} F)
    (hC : HasSmallUniversalColimits.{v,u} (C))
    (hD : HasSmallUniversalColimits.{v,u} D)
    (f : (Δ[1] : SSet.{v}) ⟶ C)
    (hRep : ∀ e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj (C),
      e ≫ arrowEndpoint _ 1 = f → IsCartesianEdge (arrowEndpoint _ 1) e →
      pullbackOtherLegSource e ∈ Set.range (j.app (op ⦋0⦌)) →
      IsLimitDiagram (arrowCoherentSquare e ≫ F))
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj (C))
    (he : e ≫ arrowEndpoint _ 1 = f) (hc : IsCartesianEdge (arrowEndpoint _ 1) e) :
    IsLimitDiagram (arrowCoherentSquare e ≫ F) := by
  have hpC := (hC (Δ[0] : SSet.{v})).1
  have hpD := (hD (Δ[0] : SSet.{v})).1
  let : InnerFibration (arrowEndpoint D 1) := hpD.innerFibration
  let : (fixedTargetArrowFiber (edgeEndpointPoint (f ≫ F) 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint D 1) (edgeEndpointPoint (f ≫ F) 0))
  obtain ⟨g, G, x, hG, hComp⟩ := exists_arrowPullbackFunctor_with_component hpC e he hc
  obtain ⟨g', G', hG'⟩ := exists_arrowPullbackFunctor hpD (f ≫ F)
  obtain ⟨T, h₀, h₁, hT⟩ := exists_arrowSlicePullbackComparison hpD f F G G' hG'
  have hExist {K : SSet.{v}} [FunctorToTypes.Small.{u} K] {E : SSet.{v}}
      (h : PresheafAmbient.AdmitsSmallColimits.{u,v} E) (d : K ⟶ E) :
      ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hCol⟩ := h d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hCol
  have hPres : ∀ i : Fin 2, PresheafAmbient.PreservesSmallColimits.{u,v} (intervalFace _ i ≫ T) := by
    intro i K _ q hq
    fin_cases i
    · change IsColimitDiagram (q ≫ (intervalFace _ 0 ≫ T))
      rw [h₀, ← Category.assoc]
      exact isColimitDiagram_comp_arrowEndpointSliceMap f F 0 (hExist hColC) hF
        ((hC K).2 f g ⟨G, hG⟩ q hq)
    · change IsColimitDiagram (q ≫ (intervalFace _ 1 ≫ T))
      rw [h₁, ← Category.assoc]
      exact (hD K).2 (f ≫ F) g' ⟨G', hG'⟩ _
        (isColimitDiagram_comp_arrowEndpointSliceMap f F 1 (hExist hColC) hF hq)
  have hIso (y : (fixedTargetArrowFiber (edgeEndpointPoint f 1)) _⦋0⦌)
      (hy : (fixedTargetSource (edgeEndpointPoint f 1)).app (op ⦋0⦌) y ∈
        Set.range (j.app (op ⦋0⦌))) :
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge y ≫ T)))) := by
    let a := intervalEdge y ≫ G.hom ≫ pullback.fst (arrowEndpoint C 1) f
    apply (hT y).2
    have hb : a ≫ arrowEndpoint C 1 = f := by
      change (intervalEdge y ≫ G.hom ≫ pullback.fst (arrowEndpoint C 1) f) ≫ arrowEndpoint C 1 = f
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc G.hom]
      change intervalEdge y ≫ (G.hom ≫ (arrowPullbackCorrespondence f).projection) ≫ f = _
      rw [G.over, lift_snd_assoc, Category.id_comp]
    have hCart : IsCartesianEdge (arrowEndpoint C 1) a :=
      (hpC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) f) _).1 (hG y)
    exact hRep a hb hCart ((pullbackOtherLegSource_component G y).symm ▸ hy)
  have hh := (hT x).1 (isIso_intervalComponent_of_smallDensityCones j hJ _ T hPres hIso x)
  rwa [hComp] at hh

set_option backward.isDefEq.respectTransparency false in
/-- The first detection in Proposition 6.1.5.2. For the literal edge `f`,
preservation of its pullbacks can be checked against arrows whose domain is
representable. The conclusion concerns the image of the supplied entire square. -/
theorem isLimitDiagram_pullbackAlong_of_printedYoneda {A : SSet.{u}} {D : SSet.{u+1}} [D.Quasicategory]
    (F : printedPresheaves A ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,u+1} F)
    (hC : HasSmallUniversalColimits.{u+1,u} (printedPresheaves A))
    (hD : HasSmallUniversalColimits.{u+1,u} D)
    (f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves A)
    (hRep : ∀ e : (Δ[1] : SSet.{u+1}) ⟶ (ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves A),
      e ≫ arrowEndpoint _ 1 = f → IsCartesianEdge (arrowEndpoint _ 1) e →
      pullbackOtherLegSource e ∈ Set.range ((printedYonedaEmbedding A).app (op ⦋0⦌)) →
      IsLimitDiagram (arrowCoherentSquare e ≫ F))
    (e : (Δ[1] : SSet.{u+1}) ⟶ (ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves A))
    (he : e ≫ arrowEndpoint _ 1 = f) (hc : IsCartesianEdge (arrowEndpoint _ 1) e) :
    IsLimitDiagram (arrowCoherentSquare e ≫ F) :=
  isLimitDiagram_pullbackAlong_of_smallDensityCones (printedYonedaEmbedding A)
    (hasSmallDensityCones_printedYoneda A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
    F hF hC hD f hRep e he hc

end HigherToposTheory

module

public import HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport
import all HigherToposTheory.Chapter6.PullbackStableSaturationDiagonalTransport
import all HigherToposTheory.Chapter2.LeftFibrationTransportSquare
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all LeanFormalizations.Quasicategories.EdgeTransport
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter4.LimitSectionNaturality
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The strict Kan map of a spaces edge

A family of sections of the relative nerve over an initial index computes
transport along the corresponding strict arrow. The pointed classifier
identifies it with transport in the actual quasicategory of spaces,
represented by the universe lift of the opposite Kan map. The lift and
opposite are fully faithful on Kan homotopy classes and preserve connected
components.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.PullbackStableSaturation.DiagonalTransport

noncomputable section

private theorem sectionOfCylinder_evaluation_fst {A E S : SSet.{u}} (p : E ⟶ S)
    (f : (Δ[1] : SSet.{u}) ⟶ S) (Q : (Δ[1] : SSet.{u}) ⊗ A ⟶ E)
    (hQ : Q ≫ p = fst _ _ ≫ f) (i : Fin 2) :
    (sectionSpaceHomEquiv p f A).symm ⟨Q, hQ⟩ ≫ edgeSectionEvaluation p f i ≫
      pullback.fst p (stdSimplex.δ i ≫ f) = leftCylinderEndpoint i.rev A ≫ Q := by
  rw [show edgeSectionEvaluation p f i = pointSectionEvaluation p f (stdSimplex.δ i) from rfl,
    pointSectionEvaluation_fst_eq_family, Equiv.apply_symm_apply]
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst]
    fin_cases i <;> rfl
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd,
      leftCylinderEndpoint, CartesianMonoidalCategory.lift_snd]

private theorem transportedArrow_iso_of_cylinder {A B E S : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (p : E ⟶ S) (hp : leftFibrations p) {x y : S _⦋0⦌} (e : S.Edge x y) (k : A ⟶ B)
    (a : A ⟶ pullback p (SSet.yonedaEquiv.symm x))
    (b : B ⟶ pullback p (SSet.yonedaEquiv.symm y))
    (ha : HasSimplicialHomotopyInverse a) (hb : HasSimplicialHomotopyInverse b)
    (Q : (Δ[1] : SSet.{u}) ⊗ A ⟶ E)
    (hQ : Q ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : leftCylinderEndpoint 0 A ≫ Q = a ≫ pullback.fst _ _)
    (h₁ : leftCylinderEndpoint 1 A ≫ Q = k ≫ b ≫ pullback.fst _ _) :
    Nonempty (Arrow.mk (classOf (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) k) ≅
      Arrow.mk (transportOnEdge p hp e)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let X := vertexFiber p hp (SSet.yonedaEquiv.symm x)
  let Y := vertexFiber p hp (SSet.yonedaEquiv.symm y)
  let T : KanHomotopyCategory.{u} := ⟨_, kanComplex_sectionSpace_left hp f⟩
  let s := (sectionSpaceHomEquiv p f A).symm ⟨Q, hQ⟩
  have hs₀ : s ≫ edgeSourceEvaluation p e = a := by
    apply pullback.hom_ext
    · simp only [edgeSourceEvaluation, Category.assoc]
      rw [pullback_fst_after_point_cast p (KanHomotopyCategory.edgeMap_source e)]
      exact (sectionOfCylinder_evaluation_fst p f Q hQ 1).trans h₀
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hs₁ : s ≫ edgeTargetEvaluation p e = k ≫ b := by
    apply pullback.hom_ext
    · simp only [edgeTargetEvaluation, Category.assoc]
      rw [pullback_fst_after_point_cast p (KanHomotopyCategory.edgeMap_target e)]
      exact (sectionOfCylinder_evaluation_fst p f Q hQ 0).trans h₁
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨hIso, hT⟩ := transportOnEdge_eq_inv_source_comp_target p hp e
  let sa : T ⟶ X := classOf (edgeSourceEvaluation p e)
  let sb : T ⟶ Y := classOf (edgeTargetEvaluation p e)
  let : IsIso sa := hIso
  let ka : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let kb : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let ca : ka ⟶ X := classOf a
  let cb : kb ⟶ Y := classOf b
  let ck : ka ⟶ kb := classOf k
  let cs : ka ⟶ T := classOf s
  have hsa : cs ≫ sa = ca := congrArg (classOf (X := ka) (Y := X)) hs₀
  have hsb : cs ≫ sb = ck ≫ cb := congrArg (classOf (X := ka) (Y := Y)) hs₁
  let : IsIso ca := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 ha
  let : IsIso cb := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hb
  refine ⟨Arrow.isoMk (asIso ca) (asIso cb) ?_⟩
  change ca ≫ transportOnEdge p hp e = ck ≫ cb
  rw [hT]
  change ca ≫ inv sa ≫ sb = _
  rw [← hsa, Category.assoc, IsIso.hom_inv_id_assoc, hsb]

open HigherToposTheory.RelativeNerve

private def initialRelativeSimplex {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a : C} (ha : IsInitial a) (d : SimplexCategory) (σ : ComposableArrows C d.len)
    (v : (F.obj a).obj (op d)) : Simplex F d.len where
  base := σ
  value j := stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
    SSet.yonedaEquiv.symm v ≫ F.map (ha.to (σ.obj j))
  compatible {i j} h := by
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, prefixInclusion_comp, ← F.map_comp]
    exact congrArg (fun k ↦ stdSimplex.map _ ≫ SSet.yonedaEquiv.symm v ≫ F.map k) (ha.hom_ext _ _)

private def initialRelativeFamily {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a : C} (ha : IsInitial a) : nerve C ⊗ F.obj a ⟶ relativeNerve F where
  app d := ↾fun x ↦ initialRelativeSimplex F ha d.unop x.1 x.2
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    intro ⟨σ, v⟩
    change initialRelativeSimplex F ha e.unop ((nerve C).map g σ) ((F.obj a).map g v) =
      (initialRelativeSimplex F ha d.unop σ v).restrict g.unop
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    have h : SSet.yonedaEquiv.symm ((F.obj a).map g v) =
        SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm v := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    change stdSimplex.map _ ≫ SSet.yonedaEquiv.symm ((F.obj a).map g v) ≫ _ =
      stdSimplex.map _ ≫ stdSimplex.map _ ≫ SSet.yonedaEquiv.symm v ≫ _
    rw [h]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, prefixRestriction_comp_inclusion]
    rfl

@[reassoc] private theorem initialRelativeFamily_over {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a : C} (ha : IsInitial a) : initialRelativeFamily F ha ≫ relativeNerveProjection F = fst _ _ := rfl

private theorem initialRelativeFamily_point {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    {a : C} (ha : IsInitial a) (b : C) :
    lift (SSet.const (nerveEquiv.symm b)) (𝟙 (F.obj a)) ≫ initialRelativeFamily F ha =
      F.map (ha.to b) ≫ relativeNerveFiberInclusion F b := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  change initialRelativeSimplex F ha d.unop ((SSet.const (X := F.obj a) (Y := nerve C) (nerveEquiv.symm b)).app d v) v =
    constantBaseSimplex F b d.unop ((F.map (ha.to b)).app d v)
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change stdSimplex.map _ ≫ SSet.yonedaEquiv.symm v ≫ F.map (ha.to b) =
    stdSimplex.map _ ≫ SSet.yonedaEquiv.symm ((F.map (ha.to b)).app d v)
  rw [SSet.yonedaEquiv_symm_comp]

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private abbrev relativeLiftPoint {C : Type u} [SmallCategory C] (a : C) :
    (Δ[0] : SSet.{u + 1}) ⟶ U.obj (nerve C) :=
  SSet.const (ULift.up (nerveEquiv.symm a))

private abbrev relativeLiftProjection {C : Type u} [SmallCategory C] (G : C ⥤ SSet.{u}) :
    U.obj (relativeNerve G) ⟶ U.obj (nerve C) :=
  U.map (relativeNerveProjection G)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_relativeLiftVertexIn {C : Type u} [SmallCategory C] (G : C ⥤ SSet.{u})
    (a : C) :
    IsPullback (U.map (relativeNerveFiberInclusion G a)) (stdSimplex.isTerminalObj₀.from _)
      (relativeLiftProjection G) (relativeLiftPoint a) := by
  let v : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (nerveEquiv.symm a)
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan U.{u} := by unfold U SSet.uliftFunctor; infer_instance
  have hv : e.hom ≫ relativeLiftPoint a = U.map v := by
    rw [SSet.comp_const]
    rfl
  exact ((isPullback_relativeNerveFiber G a).map U).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by exact stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simpa using hv.symm)

private abbrev relativeLiftEdge {C : Type u} [SmallCategory C] {a b : C} (r : a ⟶ b) :
    (Δ[1] : SSet.{u + 1}) ⟶ U.obj (nerve C) :=
  SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ r))

set_option backward.isDefEq.respectTransparency false in
private theorem relativeLiftEdge_points {C : Type u} [SmallCategory C] {a b : C} (r : a ⟶ b) :
    stdSimplex.δ (1 : Fin 2) ≫ relativeLiftEdge r = relativeLiftPoint a ∧
    stdSimplex.δ (0 : Fin 2) ≫ relativeLiftEdge r = relativeLiftPoint b := by
  have he : SSet.yonedaEquiv (relativeLiftEdge r) = ULift.up (ComposableArrows.mk₁ r) :=
    SSet.yonedaEquiv.apply_symm_apply _
  constructor <;> apply SSet.yonedaEquiv.injective <;>
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_const]
  · exact congrArg ULift.up (nerve.edgeMk r).src_eq
  · exact congrArg ULift.up (nerve.edgeMk r).tgt_eq

private def relativeLiftCylinder {C : Type u} [SmallCategory C] (G : C ⥤ SSet.{u}) {a b : C}
    (ha : IsInitial a) (r : a ⟶ b) :
    (Δ[1] : SSet.{u + 1}) ⊗ U.obj (G.obj a) ⟶ U.obj (relativeNerve G) :=
  (relativeLiftEdge r ▷ U.obj (G.obj a)) ≫ Functor.LaxMonoidal.μ U (nerve C) (G.obj a) ≫
    U.map (initialRelativeFamily G ha)

@[reassoc] private theorem relativeLiftCylinder_over {C : Type u} [SmallCategory C] (G : C ⥤ SSet.{u})
    {a b : C} (ha : IsInitial a) (r : a ⟶ b) :
    relativeLiftCylinder G ha r ≫ relativeLiftProjection G = fst _ _ ≫ relativeLiftEdge r := by
  unfold relativeLiftCylinder relativeLiftProjection
  simp only [Category.assoc]
  rw [← Functor.map_comp, initialRelativeFamily_over, Functor.Monoidal.μ_fst,
    CartesianMonoidalCategory.whiskerRight_fst]

private theorem relativeLiftCylinder_endpoint {C : Type u} [SmallCategory C] (G : C ⥤ SSet.{u})
    {a b : C} (ha : IsInitial a) (r : a ⟶ b) (i : Fin 2) :
    leftCylinderEndpoint i (U.obj (G.obj a)) ≫ relativeLiftCylinder G ha r =
      U.map (G.map (ha.to (if i = 0 then a else b))) ≫ U.map (relativeNerveFiberInclusion G _) := by
  let c := if i = 0 then a else b
  have hi : (SSet.const (X := U.obj (G.obj a)) (stdSimplex.obj₀Equiv.symm i)) ≫ relativeLiftEdge r =
      SSet.const (ULift.up (nerveEquiv.symm c)) := by
    fin_cases i <;> rw [SSet.const_comp] <;> rfl
  have hl : leftCylinderEndpoint i (U.obj (G.obj a)) ≫
      (relativeLiftEdge r ▷ U.obj (G.obj a)) ≫ Functor.LaxMonoidal.μ U (nerve C) (G.obj a) =
      U.map (lift (SSet.const (Y := nerve C) (nerveEquiv.symm c)) (𝟙 (G.obj a))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    have hix := ConcreteCategory.congr_hom (congrArg (fun m : U.obj (G.obj a) ⟶ U.obj (nerve C) ↦ m.app d) hi) x
    change (Functor.LaxMonoidal.μ U (nerve C) (G.obj a)).app d
      (((SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ relativeLiftEdge r).app d) x, x) =
      ULift.up ((((SSet.const (X := U.obj (G.obj a)) (Y := U.obj (nerve C))
        (ULift.up (nerveEquiv.symm c))).app d) x).down, x.down)
    rw [liftProduct_apply, hix]
    rfl
  unfold relativeLiftCylinder
  rw [reassoc_of% hl, ← Functor.map_comp, initialRelativeFamily_point, Functor.map_comp]

private abbrev strictRelativeVertex {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) (a : C) :
    (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} :=
  relativeLiftPoint a ≫ strictKanDiagramNerve F hF

private def strictRelativeVertexComparison {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) (a : C) :
    U.obj ((F ⋙ SSet.opFunctor).obj a) ⟶
      pullback pointedSpacesProjection (strictRelativeVertex F hF a) :=
  (isPullback_relativeLiftVertexIn (F ⋙ SSet.opFunctor) a).isoPullback.hom ≫
    ((Over.pullback (relativeLiftPoint a)).map (strictKanDiagramComparison F hF)).left ≫
    (pullbackLeftPullbackSndIso pointedSpacesProjection (strictKanDiagramNerve F hF) (relativeLiftPoint a)).hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem strictRelativeVertexComparison_fst {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) (a : C) :
    strictRelativeVertexComparison F hF a ≫ pullback.fst _ _ =
      U.map (relativeNerveFiberInclusion (F ⋙ SSet.opFunctor) a) ≫
        (strictKanDiagramComparison F hF).left ≫ pullback.fst _ _ := by
  let m := strictKanDiagramComparison F hF
  let q := strictKanDiagramNerve F hF
  let v := relativeLiftPoint a
  let r := relativeLiftProjection (F ⋙ SSet.opFunctor)
  let j := (isPullback_relativeLiftVertexIn (F ⋙ SSet.opFunctor) a).isoPullback.hom
  have hm : ((Over.pullback v).map m).left ≫ pullback.fst (pullback.snd pointedSpacesProjection q) v =
      pullback.fst r v ≫ m.left := pullback.lift_fst _ _ _
  have hj : j ≫ pullback.fst r v = U.map (relativeNerveFiberInclusion (F ⋙ SSet.opFunctor) a) :=
    IsPullback.isoPullback_hom_fst _
  change (j ≫ ((Over.pullback v).map m).left ≫
      (pullbackLeftPullbackSndIso pointedSpacesProjection q v).hom) ≫
      pullback.fst pointedSpacesProjection (v ≫ q) =
    U.map (relativeNerveFiberInclusion (F ⋙ SSet.opFunctor) a) ≫ m.left ≫
      pullback.fst pointedSpacesProjection q
  simp only [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, reassoc_of% hm, reassoc_of% hj]

set_option backward.isDefEq.respectTransparency false in
private theorem strictRelativeVertexComparison_homotopyInverse {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) (a : C) :
    HasSimplicialHomotopyInverse (strictRelativeVertexComparison F hF a) := by
  let v := relativeLiftPoint a
  let q := strictKanDiagramNerve F hF
  let : ((F ⋙ SSet.opFunctor).obj a).KanComplex := by
    let : (F.obj a).KanComplex := hF a
    exact inferInstanceAs (F.obj a).op.KanComplex
  let : (U.obj ((F ⋙ SSet.opFunctor).obj a)).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  let : (Δ[0] : SSet.{u + 1}).KanComplex := by
    change HomotopicalAlgebra.Fibration (terminal.from (Δ[0] : SSet.{u + 1}))
    let : IsIso (terminal.from (Δ[0] : SSet.{u + 1})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    infer_instance
  let : (pullback pointedSpacesProjection (strictRelativeVertex F hF a)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ leftFibrations_pointedSpacesProjection _
  apply (hasSimplicialHomotopyInverse_iff_geometric _).2
  have hGeom : simplicialGeometricWeakEquivalences (((Over.pullback v).map
      (strictKanDiagramComparison F hF)).left) := by
    have hFop : ∀ a, ((F ⋙ SSet.opFunctor).obj a).KanComplex := fun a ↦ by
      let : (F.obj a).KanComplex := hF a
      exact inferInstanceAs (F.obj a).op.KanComplex
    have hw := geometric_liftOpposite_vertexFiberMap
      (relativeNerveToCoherentUnstraightening (F ⋙ SSet.opFunctor))
      (relativeNerveToCoherentUnstraightening_pointwise _ hFop) (oppositeBase C) v
    rw [strictKanDiagramComparison, Functor.map_comp, Functor.map_comp, Over.comp_left,
      Over.comp_left, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact hw
  unfold strictRelativeVertexComparison
  rw [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hGeom

private theorem transportedArrow_eq_of_edge {d : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    {x y : spaces.{u} _⦋0⦌} (e : spaces.{u}.Edge x y) (he : SSet.yonedaEquiv.symm e.edge = d) :
    transportedArrow d = Arrow.mk (liftedSpacesTransport.map (SSet.HomotopyCategory.homMk e)) := by
  have hd : Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge d)) =
      Arrow.mk (SSet.HomotopyCategory.homMk e) := by
    apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
    exact (congrArg SSet.yonedaEquiv he).symm.trans (SSet.yonedaEquiv.apply_symm_apply _)
  exact congrArg (Functor.mapArrow liftedSpacesTransport.{u}).obj hd

private def pointedTransportArrowIso {x y : spaces.{u} _⦋0⦌} (e : spaces.{u}.Edge x y) :
    Arrow.mk (transportOnEdge pointedSpacesProjection leftFibrations_pointedSpacesProjection e) ≅
      Arrow.mk (liftedSpacesTransport.map (SSet.HomotopyCategory.homMk e)) := by
  let v := spacesFibreTransport.{u}.isoCopyObj liftedVertexSpace spaceFibreIsoLift
  let hclass := leftFibrationTransportFunctor_map_homMk pointedSpacesProjection leftFibrations_pointedSpacesProjection e
  let j := congrArg (fun f : spacesFibreTransport.obj (SSet.HomotopyCategory.mk x) ⟶
      spacesFibreTransport.obj (SSet.HomotopyCategory.mk y) ↦ Arrow.mk f) hclass.symm
  exact eqToIso j ≪≫ Arrow.isoMk (v.app _) (v.app _) (v.hom.naturality _).symm

private abbrev strictRelativeVertexComparisonTo {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) (a : C) {v : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : strictRelativeVertex F hF a = v) :
    U.obj ((F ⋙ SSet.opFunctor).obj a) ⟶ pullback pointedSpacesProjection v :=
  strictRelativeVertexComparison F hF a ≫ eqToHom (congrArg (fun t : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback pointedSpacesProjection t) h)

@[reassoc] private theorem strictRelativeVertexComparisonTo_fst {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) (a : C)
    {v : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (h : strictRelativeVertex F hF a = v) :
    strictRelativeVertexComparisonTo F hF a h ≫ pullback.fst pointedSpacesProjection v =
      U.map (relativeNerveFiberInclusion (F ⋙ SSet.opFunctor) a) ≫
        (strictKanDiagramComparison F hF).left ≫ pullback.fst _ _ := by
  change (strictRelativeVertexComparison F hF a ≫ _) ≫ _ = _
  rw [Category.assoc, pullback_fst_after_point_cast _ h, strictRelativeVertexComparison_fst]

private theorem strictRelativeVertexComparisonTo_homotopyInverse {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) (a : C)
    {v : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (h : strictRelativeVertex F hF a = v) :
    HasSimplicialHomotopyInverse (strictRelativeVertexComparisonTo F hF a h) := by
  cases h
  change HasSimplicialHomotopyInverse (strictRelativeVertexComparison F hF a ≫ 𝟙 _)
  rw [Category.comp_id]
  exact strictRelativeVertexComparison_homotopyInverse F hF a

set_option backward.isDefEq.respectTransparency false in
private theorem transportedArrow_strictInitialEdge {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) {a b : C}
    (ha : IsInitial a) (r : a ⟶ b) :
    let G := F ⋙ SSet.opFunctor
    let A : KanHomotopyCategory.{u + 1} :=
      ⟨U.obj (G.obj a), (kanComplex_ulift_iff _).2 (by let : (F.obj a).KanComplex := hF a; exact inferInstanceAs (F.obj a).op.KanComplex)⟩
    let B : KanHomotopyCategory.{u + 1} :=
      ⟨U.obj (G.obj b), (kanComplex_ulift_iff _).2 (by let : (F.obj b).KanComplex := hF b; exact inferInstanceAs (F.obj b).op.KanComplex)⟩
    Nonempty (transportedArrow (relativeLiftEdge r ≫ strictKanDiagramNerve F hF) ≅
      Arrow.mk (classOf (X := A) (Y := B) (U.map (G.map r)))) := by
  intro G A B
  let : (U.obj (G.obj a)).KanComplex := A.isKan
  let : (U.obj (G.obj b)).KanComplex := B.isKan
  let q := strictKanDiagramNerve F hF
  let m := strictKanDiagramComparison F hF
  let p := pointedSpacesProjection.{u}
  let e₀ := typedEdgeOfFaces (relativeLiftEdge r) (relativeLiftEdge_points r).1 (relativeLiftEdge_points r).2
  let e := e₀.map q
  have hEdge : SSet.yonedaEquiv.symm e.edge = relativeLiftEdge r ≫ q := by
    change SSet.yonedaEquiv.symm (q.app _ (SSet.yonedaEquiv (relativeLiftEdge r))) = _
    exact (yonedaSimplexMap q _ (SSet.yonedaEquiv (relativeLiftEdge r))).symm.trans
      (congrArg (· ≫ q) (SSet.yonedaEquiv.symm_apply_apply _))
  have hA : strictRelativeVertex F hF a = SSet.yonedaEquiv.symm (q.app _ (ULift.up (nerveEquiv.symm a))) := by
    change SSet.const _ ≫ q = _
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  have hB : strictRelativeVertex F hF b = SSet.yonedaEquiv.symm (q.app _ (ULift.up (nerveEquiv.symm b))) := by
    change SSet.const _ ≫ q = _
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  let va := strictRelativeVertexComparisonTo F hF a hA
  let vb := strictRelativeVertexComparisonTo F hF b hB
  let Q := relativeLiftCylinder G ha r ≫ m.left ≫ pullback.fst p q
  have hQ : Q ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [hEdge]
    have w : m.left ≫ pullback.snd p q = relativeLiftProjection G := m.w
    change (relativeLiftCylinder G ha r ≫ m.left ≫ pullback.fst p q) ≫ p = _
    simp only [Category.assoc, pullback.condition, ← Category.assoc m.left, w,
      relativeLiftCylinder_over_assoc]
  have h₀ : leftCylinderEndpoint 0 A.obj ≫ Q = va ≫ pullback.fst _ _ := by
    change leftCylinderEndpoint 0 A.obj ≫ relativeLiftCylinder G ha r ≫ _ = _
    have hId : U.map (G.map (𝟙 a)) = 𝟙 (U.obj (G.obj a)) :=
      (congrArg U.map (G.map_id a)).trans (U.map_id _)
    rw [reassoc_of% relativeLiftCylinder_endpoint, ite_eq_left rfl,
      show ha.to a = 𝟙 a from ha.hom_ext _ _, hId, Category.id_comp, strictRelativeVertexComparisonTo_fst]
  have h₁ : leftCylinderEndpoint 1 A.obj ≫ Q = U.map (G.map r) ≫ vb ≫ pullback.fst _ _ := by
    change leftCylinderEndpoint 1 A.obj ≫ relativeLiftCylinder G ha r ≫ _ = _
    rw [reassoc_of% relativeLiftCylinder_endpoint, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      show ha.to b = r from ha.hom_ext _ _, strictRelativeVertexComparisonTo_fst]
  obtain ⟨iso⟩ := transportedArrow_iso_of_cylinder p leftFibrations_pointedSpacesProjection e
    (U.map (G.map r)) va vb (strictRelativeVertexComparisonTo_homotopyInverse F hF a hA)
    (strictRelativeVertexComparisonTo_homotopyInverse F hF b hB) Q hQ h₀ h₁
  exact ⟨eqToIso (transportedArrow_eq_of_edge e hEdge) ≪≫ (pointedTransportArrowIso e).symm ≪≫ iso.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem strictKanEdge_eq_ordinary {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).KanComplex) {a b : C} (r : a ⟶ b) :
    relativeLiftEdge r ≫ strictKanDiagramNerve F hF = ordinaryIntervalEdge ((strictKanDiagram F hF).map r) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, relativeLiftEdge, ordinaryIntervalEdge]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change ordinaryChainSimplex (ComposableArrows.mk₁ r ⋙ strictKanDiagram F hF) = _
  congr 1
  apply ComposableArrows.ext₁
  · rfl
  · rfl
  · simp

private abbrev liftOpKan (A : SSet.{u}) [A.KanComplex] : KanHomotopyCategory.{u + 1} :=
  ⟨U.obj A.op, (kanComplex_ulift_iff _).2 inferInstance⟩

/-- The ordinary edge of spaces associated to a simplicial map between Kan complexes. -/
def strictEdgeKan {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (g : A ⟶ B) :
    (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  ordinaryIntervalEdge (a := KanCat.of A) (b := KanCat.of B) (ObjectProperty.homMk g)

private theorem transported_strictEdgeKan {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (g : A ⟶ B) :
    Nonempty (transportedArrow (strictEdgeKan g) ≅
      Arrow.mk (classOf (X := liftOpKan A) (Y := liftOpKan B) (U.map (opFunctor.map g)))) := by
  let C := ULift.{u} (Fin 2)
  let down : C ⥤ Fin 2 := ULift.orderIso.monotone.functor
  let F := down ⋙ ComposableArrows.mk₁ g
  let zero : C := ULift.up 0
  let one : C := ULift.up 1
  have hF (i : C) : (F.obj i).KanComplex := by
    obtain ⟨i⟩ := i
    fin_cases i
    · exact inferInstanceAs A.KanComplex
    · exact inferInstanceAs B.KanComplex
  let h0 : IsInitial zero :=
    IsInitial.ofUniqueHom (fun i ↦ homOfLE (Fin.zero_le i.down)) (fun _ _ ↦ Subsingleton.elim _ _)
  let r : zero ⟶ one := homOfLE (Fin.zero_le (1 : Fin 2))
  have hFg : F.map r = g := by with_unfolding_all rfl
  have hEdge : relativeLiftEdge r ≫ strictKanDiagramNerve F hF = strictEdgeKan g := by
    rw [strictKanEdge_eq_ordinary]
    have hmap : ((strictKanDiagram F hF).map r : KanCat.of A ⟶ KanCat.of B) = ObjectProperty.homMk g := by
      apply ObjectProperty.hom_ext
      exact hFg
    exact congrArg ordinaryIntervalEdge hmap
  have h := transportedArrow_strictInitialEdge F hF h0 r
  dsimp only at h
  rw [hEdge] at h
  have hr : U.map ((F ⋙ opFunctor).map r) = U.map (opFunctor.map g) := by
    exact congrArg (fun p : A ⟶ B ↦ U.map (opFunctor.map p)) hFg
  exact (congrArg (fun k ↦ Nonempty (transportedArrow (strictEdgeKan g) ≅
    Arrow.mk (classOf (X := liftOpKan A) (Y := liftOpKan B) k))) hr).mp h

/-- Every edge of spaces arises from a strict map between its Kan complexes. -/
theorem exists_strictEdgeKan (d : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    ∃ (A B : SSet.{u}) (hA : A.KanComplex) (hB : B.KanComplex) (g : A ⟶ B),
      @strictEdgeKan A B hA hB g = d := by
  let D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  let t := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let d' := d ≫ t.inv
  let X := coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ d'))
  let Y := coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d'))
  let e : CoherentNerveEdge (C := D) X Y := ⟨d', rfl, rfl⟩
  let P := coherentNerveEdgeEquiv X Y e
  let k : (show KanCat.{u} from X) ⟶ (show KanCat.{u} from Y) := (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm P.down)
  have hk : ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} k)) = P := by
    change ULift.up (SSet.unitHomEquiv _ ((eHomEquiv SSet.{u}) ((eHomEquiv SSet.{u}).symm
      ((SSet.unitHomEquiv _).symm P.down)))) = P
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hEdge := ordinaryIntervalEdge_lift k
  change ((coherentNerveEdgeEquiv X Y).symm (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} k)))).val
    ≫ t.hom = ordinaryIntervalEdge k at hEdge
  rw [hk] at hEdge
  change ((coherentNerveEdgeEquiv X Y).symm (coherentNerveEdgeEquiv X Y e)).val ≫ t.hom = _ at hEdge
  rw [Equiv.symm_apply_apply] at hEdge
  exact ⟨X.obj, Y.obj, X.property, Y.property, k.hom,
    hEdge.symm.trans ((Category.assoc d t.inv t.hom).trans (by rw [t.inv_hom_id, Category.comp_id]))⟩

private theorem localized_map_op_of_eq {A B : SSet.{u}} {f g : A ⟶ B}
    (h : toKanHomotopyCategory.map f = toKanHomotopyCategory.map g) :
    toKanHomotopyCategory.map (opFunctor.map f) = toKanHomotopyCategory.map (opFunctor.map g) := by
  have hG : anodyneExtensions.IsInvertedBy (opFunctor ⋙ toKanHomotopyCategory) :=
    fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_opFunctor_map hi)
  let : toKanHomotopyCategory.{u}.IsLocalization anodyneExtensions := toKanHomotopyCategory_isLocalization
  let J := Localization.lift (opFunctor ⋙ toKanHomotopyCategory) hG toKanHomotopyCategory
  let e := Localization.fac (opFunctor ⋙ toKanHomotopyCategory) hG toKanHomotopyCategory
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  change J.map (toKanHomotopyCategory.map f) ≫ _ = _ ≫ toKanHomotopyCategory.map (opFunctor.map f) at hf
  change J.map (toKanHomotopyCategory.map g) ≫ _ = _ ≫ toKanHomotopyCategory.map (opFunctor.map g) at hg
  apply (cancel_epi (e.hom.app A)).1
  exact hf.symm.trans ((congrArg (fun m ↦ J.map m ≫ e.hom.app B) h).trans hg)

private theorem localized_map_op_eq_iff {A B : SSet.{u}} (f g : A ⟶ B) :
    toKanHomotopyCategory.map (opFunctor.map f) = toKanHomotopyCategory.map (opFunctor.map g) ↔
      toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  refine ⟨fun h ↦ ?_, localized_map_op_of_eq⟩
  let e := Functor.isoWhiskerRight opFunctorCompOpFunctorIso toKanHomotopyCategory
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  change toKanHomotopyCategory.map (opFunctor.map (opFunctor.map f)) ≫ _ = _ ≫ toKanHomotopyCategory.map f at hf
  change toKanHomotopyCategory.map (opFunctor.map (opFunctor.map g)) ≫ _ = _ ≫ toKanHomotopyCategory.map g at hg
  apply (cancel_epi (e.hom.app A)).1
  exact hf.symm.trans ((congrArg (· ≫ e.hom.app B) (localized_map_op_of_eq h)).trans hg)

private theorem homotopy_liftOp_iff {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f g : A ⟶ B) :
    Nonempty (SSet.Homotopy (U.map (opFunctor.map f)) (U.map (opFunctor.map g))) ↔
      Nonempty (SSet.Homotopy f g) := by
  rw [homotopy_ulift_iff, ← toKanHomotopyCategory_map_eq_iff_homotopy,
    localized_map_op_eq_iff, toKanHomotopyCategory_map_eq_iff_homotopy]

private def liftOpKanFunctor : KanHomotopyCategory.{u} ⥤ KanHomotopyCategory.{u + 1} where
  obj X := liftOpKan X.obj
  map k := Quot.liftOn k (fun f ↦ classOf (U.map (opFunctor.map f)))
    (fun f g h ↦ (classOf_eq_iff_homotopy _ _).2 ((homotopy_liftOp_iff f g).2 h))
  map_id X := by
    change classOf (X := liftOpKan X.obj) (Y := liftOpKan X.obj) (U.map (opFunctor.map (𝟙 X.obj))) = _
    rw [opFunctor.map_id, U.map_id, classOf_id]
  map_comp {X Y Z} f g := by
    induction f using Quot.inductionOn with
    | _ f =>
      induction g using Quot.inductionOn with
      | _ g =>
        change classOf (X := liftOpKan X.obj) (Y := liftOpKan Z.obj) (U.map (opFunctor.map (f ≫ g))) =
          classOf (X := liftOpKan X.obj) (Y := liftOpKan Y.obj) (U.map (opFunctor.map f)) ≫
          classOf (X := liftOpKan Y.obj) (Y := liftOpKan Z.obj) (U.map (opFunctor.map g))
        rw [← classOf_comp, opFunctor.map_comp, U.map_comp]

private instance liftOpKanFunctor.full : liftOpKanFunctor.{u}.Full where
  map_surjective {A B} h := by
    obtain ⟨g, rfl⟩ := Quot.mk_surjective h
    let F := opFunctor ⋙ U.{u}
    let : opFunctor.{u}.Full := opEquivalence.fullyFaithfulFunctor.full
    let : U.{u}.Full := fullyFaithfulSSetULift.full
    let : F.Full := Functor.Full.comp opFunctor U.{u}
    let k := F.preimage g
    exact ⟨classOf k, congrArg classOf (F.map_preimage g)⟩

private instance liftOpKanFunctor.faithful : liftOpKanFunctor.{u}.Faithful where
  map_injective {A B} {f g} h := by
    obtain ⟨a, rfl⟩ := Quot.mk_surjective f
    obtain ⟨b, rfl⟩ := Quot.mk_surjective g
    apply (classOf_eq_iff_homotopy a b).2
    exact (homotopy_liftOp_iff a b).1 ((classOf_eq_iff_homotopy _ _).1 h)

private abbrev kanObjectHom {X Y : KanHomotopyCategory.{u}} (f : X.obj ⟶ Y.obj) :
    KanCat.of X.obj ⟶ KanCat.of Y.obj := ObjectProperty.homMk f

private def kanToSpacesHo : KanHomotopyCategory.{u} ⥤ spaces.{u}.HomotopyCategory where
  obj X := SSet.HomotopyCategory.mk (spaces.ofKan (KanCat.of X.obj))
  map {X Y} k := Quot.liftOn k
    (fun f ↦ SSet.HomotopyCategory.homMk (kanOrdinaryEdge (kanObjectHom (X := X) (Y := Y) f)))
    (fun _ _ h ↦ by
      obtain ⟨h⟩ := h
      exact kanOrdinaryEdge_homotopy h)
  map_id X := kanOrdinaryEdge_id (KanCat.of X.obj)
  map_comp {X Y Z} f g := by
    induction f using Quot.inductionOn with
    | _ f =>
      induction g using Quot.inductionOn with
      | _ g =>
        exact (kanOrdinaryEdge_comp (kanObjectHom (X := X) (Y := Y) f)
          (kanObjectHom (X := Y) (Y := Z) g)).symm

private theorem kanToSpacesHo_strictEdge {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (g : A ⟶ B) :
    kanToSpacesHo.mapArrow.obj
        (Arrow.mk (classOf (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) g)) =
      Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge (strictEdgeKan g))) := by
  let k : KanCat.of A ⟶ KanCat.of B := ObjectProperty.homMk g
  change Arrow.mk (SSet.HomotopyCategory.homMk (kanOrdinaryEdge k)) = _
  apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
  exact (SSet.yonedaEquiv.apply_symm_apply _).symm

private def preimageArrowIso {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.Full] [F.Faithful] {f g : Arrow A} (e : F.mapArrow.obj f ≅ F.mapArrow.obj g) :
    f ≅ g := by
  let eL : F.obj f.left ≅ F.obj g.left := Arrow.leftFunc.mapIso e
  let eR : F.obj f.right ≅ F.obj g.right := Arrow.rightFunc.mapIso e
  refine Arrow.isoMk (F.preimageIso eL) (F.preimageIso eR) (F.map_injective ?_)
  simp only [Functor.map_comp]
  change F.map (F.preimage eL.hom) ≫ F.map g.hom = F.map f.hom ≫ F.map (F.preimage eR.hom)
  rw [Functor.map_preimage, Functor.map_preimage]
  exact e.hom.w

private theorem strictEdgeKan_iso_of_transportIso {A B A' B' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [A'.KanComplex] [B'.KanComplex] {g : A ⟶ B} {g' : A' ⟶ B'}
    (e : transportedArrow (strictEdgeKan g) ≅ transportedArrow (strictEdgeKan g')) :
    Nonempty (Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge (strictEdgeKan g))) ≅
      Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge (strictEdgeKan g')))) := by
  obtain ⟨e0⟩ := transported_strictEdgeKan g
  obtain ⟨e1⟩ := transported_strictEdgeKan g'
  let k := Arrow.mk (classOf (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩) g)
  let k' := Arrow.mk (classOf (X := ⟨A', inferInstance⟩) (Y := ⟨B', inferInstance⟩) g')
  let t : liftOpKanFunctor.mapArrow.obj k ≅ liftOpKanFunctor.mapArrow.obj k' :=
    e0.symm ≪≫ e ≪≫ e1
  exact ⟨eqToIso (kanToSpacesHo_strictEdge g).symm ≪≫
    kanToSpacesHo.mapArrow.mapIso (preimageArrowIso liftOpKanFunctor t) ≪≫
    eqToIso (kanToSpacesHo_strictEdge g')⟩

/-- An isomorphism of transported edges reflects to the original arrows in the homotopy category of spaces. -/
theorem transportedArrow_reflects_iso {d d' : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (e : transportedArrow d ≅ transportedArrow d') :
    Nonempty (Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge d)) ≅
      Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge d'))) := by
  obtain ⟨A, B, hA, hB, g, rfl⟩ := exists_strictEdgeKan d
  obtain ⟨A', B', hA', hB', g', rfl⟩ := exists_strictEdgeKan d'
  exact strictEdgeKan_iso_of_transportIso e

private def liftOpComponentEquiv (X : SSet.{u}) : π₀ X ≃ π₀ (U.obj X.op) where
  toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up (opObjEquiv.symm x))) (fun a b e ↦ by
    symm
    refine π₀.sound (Edge.mk (ULift.up (opObjEquiv.symm e.edge)) ?_ ?_)
    · change ULift.up (X.op.δ 1 (opObjEquiv.symm e.edge)) = ULift.up (opObjEquiv.symm b)
      rw [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 2).rev = 0 from rfl, e.tgt_eq]
    · change ULift.up (X.op.δ 0 (opObjEquiv.symm e.edge)) = ULift.up (opObjEquiv.symm a)
      rw [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 2).rev = 1 from rfl, e.src_eq])
  invFun := π₀.lift (fun x ↦ π₀.mk (opObjEquiv x.down)) (fun a b e ↦ by
    symm
    refine π₀.sound (Edge.mk (opObjEquiv e.edge.down) ?_ ?_)
    · rw [SSet.δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl]
      exact congrArg (fun x ↦ opObjEquiv x.down) e.tgt_eq
    · rw [SSet.δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl]
      exact congrArg (fun x ↦ opObjEquiv x.down) e.src_eq)
  left_inv c := by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact congrArg π₀.mk (opObjEquiv.apply_symm_apply x)
  right_inv c := by
    obtain ⟨⟨x⟩, rfl⟩ := π₀.mk_surjective c
    exact congrArg (fun x : X.op _⦋0⦌ ↦ π₀.mk (X := U.obj X.op) (ULift.up x)) (opObjEquiv.symm_apply_apply x)

set_option backward.isDefEq.respectTransparency false in
private theorem mapπ₀_liftOp_eq {A B : SSet.{u}} (f : A ⟶ B) (c : π₀ A) :
    mapπ₀ (U.map (opFunctor.map f)) (liftOpComponentEquiv A c) =
      liftOpComponentEquiv B (mapπ₀ f c) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  change mapπ₀ (U.map (opFunctor.map f)) (π₀.mk (ULift.up (opObjEquiv.symm x))) =
    liftOpComponentEquiv B (mapπ₀ f (π₀.mk x))
  rw [mapπ₀_mk, mapπ₀_mk]
  rfl

private theorem surjective_mapπ₀_liftOp_iff {A B : SSet.{u}} (f : A ⟶ B) :
    Function.Surjective (mapπ₀ (U.map (opFunctor.map f))) ↔ Function.Surjective (mapπ₀ f) := by
  constructor
  · intro h b
    obtain ⟨x, hx⟩ := h (liftOpComponentEquiv B b)
    obtain ⟨a, rfl⟩ := (liftOpComponentEquiv A).surjective x
    exact ⟨a, (liftOpComponentEquiv B).injective ((mapπ₀_liftOp_eq f a).symm.trans hx)⟩
  · intro h b
    obtain ⟨y, rfl⟩ := (liftOpComponentEquiv B).surjective b
    obtain ⟨x, rfl⟩ := h y
    exact ⟨liftOpComponentEquiv A x, mapπ₀_liftOp_eq f x⟩

/-- A strict commutative square with equivalences on its vertical sides
gives an isomorphism between the two represented arrows. -/
theorem strictEdgeKan_arrow_iso_of_square {A B A' B' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [A'.KanComplex] [B'.KanComplex]
    {g : A ⟶ B} {g' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ g' = g ≫ b)
    (ha : HasSimplicialHomotopyInverse a) (hb : HasSimplicialHomotopyInverse b) :
    Nonempty (Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge (strictEdgeKan g))) ≅
      Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge (strictEdgeKan g')))) := by
  let X : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let Y : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let X' : KanHomotopyCategory.{u} := ⟨A', inferInstance⟩
  let Y' : KanHomotopyCategory.{u} := ⟨B', inferInstance⟩
  let aH : X ⟶ X' := classOf a
  let bH : Y ⟶ Y' := classOf b
  let : IsIso aH := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 ha
  let : IsIso bH := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hb
  let e : Arrow.mk (classOf (X := X) (Y := Y) g) ≅ Arrow.mk (classOf (X := X') (Y := Y') g') :=
    Arrow.isoMk (asIso aH) (asIso bH) (congrArg (classOf (X := X) (Y := Y')) h)
  exact ⟨eqToIso (kanToSpacesHo_strictEdge g).symm ≪≫
    kanToSpacesHo.mapArrow.mapIso e ≪≫ eqToIso (kanToSpacesHo_strictEdge g')⟩

/-- The represented components of an ordinary Kan map give its actual
function on connected components, up to the transport comparison. -/
theorem surjective_transportedArrow_strictEdgeKan_iff {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (g : A ⟶ B) :
    Function.Surjective (KanDiagonals.kanComponents.map (transportedArrow (strictEdgeKan g)).hom) ↔
      Function.Surjective (mapπ₀ g) := by
  obtain ⟨e⟩ := transported_strictEdgeKan g
  have h := KanDiagonals.surjective_kanComponents_of_arrowIso e
  exact h.trans (surjective_mapπ₀_liftOp_iff g)

end

end HigherToposTheory.PullbackStableSaturation.DiagonalTransport

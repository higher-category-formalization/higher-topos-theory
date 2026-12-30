module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import all LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
import all HigherToposTheory.Chapter4.RepresentableRightFibrations

/-!
# The slice comparison for the mapping-space end

The point overcategory of the original target diagram maps to the right fibration
of ends by twisted evaluation. The map restricts on strict fibers to
`rightTransformationsToEnd` and carries the identity to
`endOverDiagramsIdentity`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories MorphismProperty
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

variable {K C : SSet.{u}} (E : K ⟶ C)

/-- The point overcategory at the supplied target diagram. -/
abbrev diagramSlice :=
  leftJoinExtensions (SSet.const (diagramVertex E) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C)

/-- The source diagram of an object of the point overcategory. -/
abbrev diagramSliceProjection : diagramSlice E ⟶ (ihom K).obj C :=
  leftJoinExtensionsProjection (SSet.const (diagramVertex E))

private def diagramSliceEndFamily : twistedArrow K ⊗ diagramSlice E ⟶ twistedArrow C :=
  lift (fst _ _) (snd _ _ ≫ pointOvercategoryToTwistedArrow (diagramVertex E)) ≫
    twistedPair K _ ≫ twistedMap ((ihom.ev K).app C)

private theorem diagramSliceEndFamily_source :
    diagramSliceEndFamily E ≫ twistedArrowSource C =
      (twistedArrowSource K ▷ (diagramSlice E)) ≫
        (K ◁ diagramSliceProjection E) ≫ (ihom.ev K).app C := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  change C.map (AugmentedSimplexCategory.inl' d.unop d.unop).op
    (((ihom.ev K).app C).app _ (z.1, (pointOvercategoryToTwistedArrow
      (diagramVertex E)).app d z.2)) = _
  erw [← ((ihom.ev K).app C).naturality_apply]
  change ((ihom.ev K).app C).app d ((twistedArrowSource K).app d z.1,
    (pointOvercategoryToTwistedArrow (diagramVertex E) ≫ twistedArrowSource _).app d z.2) = _
  rw [pointOvercategoryToTwistedArrow_source]
  rfl

private theorem diagramSliceEndFamily_target :
    diagramSliceEndFamily E ≫ twistedArrowTarget C =
      fst _ _ ≫ twistedArrowTarget K ≫ opFunctor.map E := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv (SSet.opObjEquiv.symm
    (C.map (AugmentedSimplexCategory.inr' d.unop d.unop).op
      (((ihom.ev K).app C).app _ (z.1, (pointOvercategoryToTwistedArrow
        (diagramVertex E)).app d z.2)))) = _
  simp only [Equiv.apply_symm_apply]
  erw [← ((ihom.ev K).app C).naturality_apply]
  change ((ihom.ev K).app C).app d
    (SSet.opObjEquiv ((twistedArrowTarget K).app d z.1),
      SSet.opObjEquiv ((pointOvercategoryToTwistedArrow (diagramVertex E) ≫
        twistedArrowTarget _).app d z.2)) =
    E.app d (SSet.opObjEquiv ((twistedArrowTarget K).app d z.1))
  rw [pointOvercategoryToTwistedArrow_target]
  have h : SSet.opObjEquiv ((SSet.const (SSet.opObjEquiv.symm (diagramVertex E)) :
      diagramSlice E ⟶ ((ihom K).obj C).op).app d z.2) =
      (SSet.const (diagramVertex E) : diagramSlice E ⟶ (ihom K).obj C).app d z.2 := by
    change SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const
      (SSet.opObjEquiv.symm (diagramVertex E)))) = SSet.yonedaEquiv (SSet.const (diagramVertex E))
    rw [SSet.opObjEquiv_yonedaEquiv_const, Equiv.apply_symm_apply]
  rw [h]
  exact evaluation_constant_diagram_app E d _ _

private theorem diagramSliceEndFamily_projection :
    diagramSliceEndFamily E ≫ twistedArrowProjection C =
      uncurry (diagramSliceProjection E ≫ endDiagramLabel E) := by
  rw [uncurry_natural_left, endDiagramLabel, uncurry_curry]
  apply Limits.prod.hom_ext
  · rw [Category.assoc, twistedArrowProjection_fst, diagramSliceEndFamily_source,
      Category.assoc, Limits.prod.lift_fst]
    have h : (twistedArrowSource K ▷ diagramSlice E) ≫ (K ◁ diagramSliceProjection E) =
        (twistedArrow K ◁ diagramSliceProjection E) ≫
          (twistedArrowSource K ▷ (ihom K).obj C) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, ← Category.assoc, h]
  · simp only [Category.assoc, twistedArrowProjection_snd, diagramSliceEndFamily_target,
      Limits.prod.lift_snd, whiskerLeft_fst_assoc]

/-- Twisted evaluation on the point overcategory, over the original diagram
quasicategory with the supplied target fixed. -/
def diagramSliceToEnd :
    Over.mk (diagramSliceProjection E) ⟶ Over.mk (endOverDiagramsProjection E) :=
  Over.homMk
    (pullback.lift (curry (diagramSliceEndFamily E)) (diagramSliceProjection E) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, diagramSliceEndFamily_projection]))
    (pullback.lift_snd _ _ _)

private theorem diagramPoint_eq_const (Z : K ⟶ C) :
    functionSpaceDiagramPoint Z = SSet.const (diagramVertex Z) := by
  rw [← SSet.yonedaEquiv_symm_zero]

private theorem diagramSliceEndFamily_fiber (Z : K ⟶ C) :
    (twistedArrow K ◁ (pullback.fst _ _ : RightTransformations Z E ⟶ diagramSlice E)) ≫
      diagramSliceEndFamily E = rightTransformationEndFamily Z E := by
  unfold diagramSliceEndFamily rightTransformationEndFamily transformationArrows
  rw [rightMappingSpaceToTwistedArrowFiber_inclusion]
  simp only [comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc]
  rfl

private theorem endOverDiagramsFiberIso_inv_fst_fst (Z : K ⟶ C) :
    (endOverDiagramsFiberIso Z E).inv ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
  let p := (ihom (twistedArrow K)).map (twistedArrowProjection C)
  let g := endDiagramLabel E
  let z := functionSpaceDiagramPoint Z
  change (endOverDiagramsFiberIso Z E).inv ≫
    pullback.fst (pullback.snd p g) z ≫ pullback.fst p g = _
  rw [endOverDiagramsFiberIso, Iso.trans_inv, Category.assoc,
    pullbackLeftPullbackSndIso_inv_fst p g z]
  exact pullback_fst_after_point_cast p (endDiagramLabel_at Z E).symm

/-- The strict fiber of the slice comparison is the direct map of
`EndReadback`, composed with the prescribed fiber identification. -/
theorem diagramSliceToEnd_fiber (Z : K ⟶ C) :
    (pullback.fst _ _ : RightTransformations Z E ⟶ diagramSlice E) ≫
      (diagramSliceToEnd E).left =
    rightTransformationsToEnd Z E ≫ (endOverDiagramsFiberIso Z E).inv ≫
      pullback.fst _ _ := by
  apply pullback.hom_ext
  · simp only [diagramSliceToEnd, Over.homMk_left, Category.assoc, pullback.lift_fst]
    rw [endOverDiagramsFiberIso_inv_fst_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, diagramSliceEndFamily_fiber]
    have h := rightTransformationEndFamily_of_test Z E (𝟙 (RightTransformations Z E))
    simp only [Category.id_comp, whiskerLeft_id] at h
    exact h.symm
  · change (pullback.fst _ _ : RightTransformations Z E ⟶ diagramSlice E) ≫
      (diagramSliceToEnd E).left ≫ endOverDiagramsProjection E = _
    have hw : (diagramSliceToEnd E).left ≫ endOverDiagramsProjection E =
        diagramSliceProjection E := (diagramSliceToEnd E).w
    rw [hw, Category.assoc, Category.assoc]
    change (pullback.fst _ _ : RightTransformations Z E ⟶ diagramSlice E) ≫
      diagramSliceProjection E = rightTransformationsToEnd Z E ≫
        (endOverDiagramsFiberIso Z E).inv ≫
          pullback.fst _ _ ≫ endOverDiagramsProjection E
    rw [pullback.condition, pullback.condition (f := endOverDiagramsProjection E)]
    simp only [← Category.assoc]
    refine congrArg (pullback.snd _ _ ≫ ·) (diagramPoint_eq_const Z).symm |>.trans ?_
    exact congrArg (· ≫ functionSpaceDiagramPoint Z) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem rightMappingIdentity_fst {X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv x x).symm (Edge.id x)) :
      (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x x) ≫ pullback.fst _ _ =
        SSet.const (pointOvercategoryIdentity x) := by
  let v := (rightMappingSpaceVertexEquiv x x).symm (Edge.id x)
  let point : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x x := SSet.yonedaEquiv.symm v
  let proj : LeanFormalizations.Quasicategories.rightMappingSpace x x ⟶ leftJoinExtensions (SSet.const x) := pullback.fst _ _
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let Y : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const x)
  let a := (adj.homEquiv Δ[0] Y).symm (point ≫ proj)
  have ha : a.right = SSet.const x := by
    change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x x point).val = _
    rw [rightMappingSpaceHomEquiv_vertex_val, Equiv.apply_symm_apply]
    have hid : (Edge.id x).edge = SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
      have h : stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm x =
          (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [← h, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [hid, Equiv.symm_apply_apply, SSet.comp_const]
  change point ≫ proj = _
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, ← (adj.homEquiv Δ[0] Y).apply_symm_apply (point ≫ proj)]
  change ((adj.homEquiv Δ[0] Y) a).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = _
  apply Under.UnderMorphism.ext
  rw [simplicialJoinUnderRight_homEquiv_app_right, Equiv.symm_apply_apply,
    pointOvercategoryIdentity_right, ha, SSet.comp_const]

/-- The slice comparison takes the original slice identity to the chosen
point of the end fibration. -/
theorem diagramSliceToEnd_identity :
    (SSet.const (pointOvercategoryIdentity (diagramVertex E)) :
      (Δ[0] : SSet.{u}) ⟶ diagramSlice E) ≫ (diagramSliceToEnd E).left =
      endOverDiagramsIdentity E := by
  rw [← rightMappingIdentity_fst, Category.assoc, diagramSliceToEnd_fiber E E]
  rfl

private abbrev diagramSliceSectionSpace :=
  sectionSpace (endOverDiagramsProjection E) (diagramSliceProjection E)

private def diagramSliceSectionPoint (f : Over.mk (diagramSliceProjection E) ⟶
    Over.mk (endOverDiagramsProjection E)) : (Δ[0] : SSet.{u}) ⟶ diagramSliceSectionSpace E :=
  (sectionSpaceHomEquiv _ _ _).symm
    ⟨fst (diagramSlice E) Δ[0] ≫ f.left, by
      rw [Category.assoc]
      exact congrArg (fst (diagramSlice E) Δ[0] ≫ ·) f.w⟩

private theorem diagramSliceSectionPoint_family (f : Over.mk (diagramSliceProjection E) ⟶
    Over.mk (endOverDiagramsProjection E)) :
    (sectionSpaceHomEquiv _ _ _ (diagramSliceSectionPoint E f)).val = fst _ _ ≫ f.left :=
  congrArg Subtype.val ((sectionSpaceHomEquiv _ _ _).apply_symm_apply _)

private theorem diagramSliceSectionPoint_evaluation
    (f g : Over.mk (diagramSliceProjection E) ⟶ Over.mk (endOverDiagramsProjection E))
    (h : (SSet.const (pointOvercategoryIdentity (diagramVertex E)) :
      (Δ[0] : SSet.{u}) ⟶ diagramSlice E) ≫ f.left =
       SSet.const (pointOvercategoryIdentity (diagramVertex E)) ≫ g.left) :
    diagramSliceSectionPoint E f ≫
        pointOvercategorySectionEvaluation (endOverDiagramsProjection E) (diagramVertex E) =
      diagramSliceSectionPoint E g ≫
        pointOvercategorySectionEvaluation (endOverDiagramsProjection E) (diagramVertex E) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pointOvercategorySectionEvaluation_fst_eq_family,
      diagramSliceSectionPoint_family]
    exact congrArg (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ ·) h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem diagramSliceFamily_endpoint (i : Fin 2)
    (f : Over.mk (diagramSliceProjection E) ⟶ Over.mk (endOverDiagramsProjection E))
    (e : (Δ[1] : SSet.{u}) ⟶ diagramSliceSectionSpace E)
    (h : stdSimplex.δ i.rev ≫ e = diagramSliceSectionPoint E f) :
    (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫
        (sectionSpaceHomEquiv _ _ _ e).val = f.left := by
  have hi : (if i = 0 then SSet.ι₀ else SSet.ι₁) =
      lift (𝟙 (diagramSlice E))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : diagramSlice E ⟶ Δ[0]) ≫
          (diagramSlice E ◁ stdSimplex.δ i.rev) := by
    fin_cases i <;>
      apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.ι₀, SSet.ι₁, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  have hf := diagramSliceSectionPoint_family E f
  change uncurry (diagramSliceSectionPoint E f ≫ pullback.fst _ _) =
    fst (diagramSlice E) Δ[0] ≫ f.left at hf
  rw [hi, Category.assoc]
  change lift _ _ ≫ (diagramSlice E ◁ stdSimplex.δ i.rev) ≫
    uncurry (e ≫ pullback.fst _ _) = _
  rw [← uncurry_natural_left, ← Category.assoc (stdSimplex.δ i.rev), h, hf, lift_fst_assoc,
    Category.id_comp]

/-- Every map extending the same slice identity is simplicially homotopic over
the original diagram base to the direct comparison. -/
theorem diagramSliceToEnd_homotopic [C.Quasicategory]
    (f : Over.mk (diagramSliceProjection E) ⟶ Over.mk (endOverDiagramsProjection E))
    (hf : (SSet.const (pointOvercategoryIdentity (diagramVertex E)) :
        (Δ[0] : SSet.{u}) ⟶ diagramSlice E) ≫ f.left = endOverDiagramsIdentity E) :
    SimplicialHomotopicOver f (diagramSliceToEnd E) := by
  let p := endOverDiagramsProjection E
  let e := pointOvercategorySectionEvaluation p (diagramVertex E)
  let v := diagramSliceSectionPoint E (diagramSliceToEnd E) ≫ e
  have h : diagramSliceSectionPoint E f ≫ e = v :=
    diagramSliceSectionPoint_evaluation E f _ (hf.trans (diagramSliceToEnd_identity E).symm)
  let : ((ihom K).obj C).Quasicategory := by infer_instance
  have hr := rlp_monomorphisms_pointOvercategorySectionEvaluation p
    (rightFibrations_endOverDiagramsProjection E) (diagramVertex E)
  obtain ⟨s, h₀, h₁, _⟩ := exists_edge_over_constant_of_rlp_monomorphisms e hr
    (diagramSliceSectionPoint E f) (diagramSliceSectionPoint E (diagramSliceToEnd E)) v h rfl
  let H := sectionSpaceHomEquiv p (diagramSliceProjection E) Δ[1] s
  exact ⟨homotopyOfSliceCylinder H.val
    (diagramSliceFamily_endpoint E 0 f s h₀)
    (diagramSliceFamily_endpoint E 1 (diagramSliceToEnd E) s h₁), H.property⟩

/-- The distinguished vertex of the original end fibration. -/
abbrev endIdentityVertex := SSet.yonedaEquiv (endOverDiagramsIdentity E)

private theorem endIdentityVertex_projection :
    (SSet.const (endIdentityVertex E) : (Δ[0] : SSet.{u}) ⟶ endOverDiagrams E) ≫
      endOverDiagramsProjection E = SSet.const (diagramVertex E) := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, endOverDiagramsIdentity_projection,
    diagramPoint_eq_const]

private def pointSliceTransport {X : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ X}
    (h : a = b) :
    Over.mk (leftJoinExtensionsProjection a) ≅ Over.mk (leftJoinExtensionsProjection b) :=
  eqToIso (congrArg (fun c ↦ Over.mk (leftJoinExtensionsProjection c)) h)

private theorem pointSliceTransport_hom_left {X : SSet.{u}} {a b : (Δ[0] : SSet.{u}) ⟶ X}
    (h : a = b) :
    (pointSliceTransport h).hom.left = eqToHom (congrArg leftJoinExtensions h) := by
  subst b
  rfl

/-- Identify the slice over the image of the distinguished end point with
the point overcategory of the original target. -/
def diagramSliceIsoBaseSlice :
    Over.mk (diagramSliceProjection E) ≅
      rightFibrationBaseSlice (endOverDiagramsProjection E) (endIdentityVertex E) :=
  pointSliceTransport (endIdentityVertex_projection E).symm

private theorem diagramSliceIsoBaseSlice_identity :
    (SSet.const (pointOvercategoryIdentity (diagramVertex E)) :
        (Δ[0] : SSet.{u}) ⟶ diagramSlice E) ≫ (diagramSliceIsoBaseSlice E).hom.left =
      (rightFibrationBaseSliceIdentity (endOverDiagramsProjection E) (endIdentityVertex E)).left := by
  change _ = SSet.const (pointOvercategoryIdentity (endIdentityVertex E)) ≫
    leftJoinExtensionsPostcomp (SSet.const (endIdentityVertex E)) (endOverDiagramsProjection E)
  rw [diagramSliceIsoBaseSlice, pointSliceTransport_hom_left]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  apply Under.UnderMorphism.ext
  erw [leftJoinExtensions_transport_right (endIdentityVertex_projection E).symm,
    pointOvercategoryIdentity_right]
  change SSet.const (diagramVertex E) = _ ≫ endOverDiagramsProjection E
  have hv : (endOverDiagramsProjection E).app (op ⦋0⦌) (endIdentityVertex E) =
      diagramVertex E := by
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv (endIdentityVertex_projection E)
  symm
  calc
    _ = SSet.const (endIdentityVertex E) ≫ endOverDiagramsProjection E :=
      congrArg (· ≫ endOverDiagramsProjection E)
        (pointOvercategoryIdentity_right (endIdentityVertex E))
    _ = _ := (SSet.const_comp _ _).trans (congrArg SSet.const hv)

/-- The Book's chosen representative and the direct twisted evaluation give
the same map up to a simplicial homotopy over the original diagram base. -/
theorem diagramSliceToEnd_homotopic_representative [C.Quasicategory] :
    SimplicialHomotopicOver
      ((diagramSliceIsoBaseSlice E).hom ≫
        rightFibrationSliceRepresentative (endOverDiagramsProjection E)
          (rightFibrations_endOverDiagramsProjection E) (endIdentityVertex E))
      (diagramSliceToEnd E) := by
  apply diagramSliceToEnd_homotopic
  rw [Over.comp_left, ← Category.assoc, diagramSliceIsoBaseSlice_identity, ← Over.comp_left,
    rightFibrationBaseSliceIdentity_comp_representative]
  change SSet.const (endIdentityVertex E) = _
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem pointwise_iff_of_slice_homotopy {S : SSet.{u}} {P Q : Over S}
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) {f g : P ⟶ Q}
    (h : SimplicialHomotopicOver f g) :
    RightFibrationPointwiseEquivalence f ↔ RightFibrationPointwiseEquivalence g := by
  have he (v : (Δ[0] : SSet.{u}) ⟶ S) :
      HasSimplicialHomotopyInverse (strictFiberMap f v) ↔
        HasSimplicialHomotopyInverse (strictFiberMap g v) := by
    let A : KanHomotopyCategory := ⟨_, kanComplex_pullback_of_rightFibrations _ hp v⟩
    let B : KanHomotopyCategory := ⟨_, kanComplex_pullback_of_rightFibrations _ hq v⟩
    rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B),
      ← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B),
      (KanHomotopyCategory.classOf_eq_iff_homotopy (X := A) (Y := B) _ _).2
        (homotopicOver_strictFiber h v)]
  exact forall_congr' he

private theorem pointwise_iff_precompose_iso {S : SSet.{u}} {P P' Q : Over S}
    (e : P ≅ P') (f : P' ⟶ Q) (hp : rightFibrations P.hom)
    (hp' : rightFibrations P'.hom) (hq : rightFibrations Q.hom) :
    RightFibrationPointwiseEquivalence (e.hom ≫ f) ↔ RightFibrationPointwiseEquivalence f := by
  apply forall_congr'
  intro v
  let : (strictFiber P v).KanComplex := kanComplex_pullback_of_rightFibrations _ hp v
  let : (strictFiber P' v).KanComplex := kanComplex_pullback_of_rightFibrations _ hp' v
  let : (strictFiber Q v).KanComplex := kanComplex_pullback_of_rightFibrations _ hq v
  let j := (Over.pullback v).mapIso e
  let a : strictFiber P v ≅ strictFiber P' v := (Over.forget (Δ[0] : SSet.{u})).mapIso j
  have hh : a.hom ≫ strictFiberMap f v = strictFiberMap (e.hom ≫ f) v :=
    strictFiberMap_comp e.hom f v
  have hi : a.inv ≫ strictFiberMap (e.hom ≫ f) v = strictFiberMap f v := by
    rw [← hh, Iso.inv_hom_id_assoc]
  exact ⟨fun h ↦ hasSimplicialHomotopyInverse_of_iso_square _ _ a.hom (𝟙 _) (by
      rw [Category.comp_id, hh]) h,
    fun h ↦ hasSimplicialHomotopyInverse_of_iso_square _ _ a.inv (𝟙 _) (by
      rw [Category.comp_id, hi]) h⟩

private def diagramSliceFiberIso (Z : K ⟶ C) :
    RightTransformations Z E ≅ strictFiber (Over.mk (diagramSliceProjection E))
      (functionSpaceDiagramPoint Z) := by
  change pullback (diagramSliceProjection E) (SSet.const (diagramVertex Z)) ≅
    pullback (diagramSliceProjection E) (functionSpaceDiagramPoint Z)
  exact eqToIso (congrArg (fun v ↦ pullback (diagramSliceProjection E) v)
    (diagramPoint_eq_const Z).symm)

private theorem diagramSliceFiberIso_square (Z : K ⟶ C) :
    (diagramSliceFiberIso E Z).hom ≫ strictFiberMap (diagramSliceToEnd E) (functionSpaceDiagramPoint Z) =
      rightTransformationsToEnd Z E ≫ (endOverDiagramsFiberIso Z E).inv := by
  apply pullback.hom_ext
  · have h : (diagramSliceFiberIso E Z).hom ≫
        pullback.fst (diagramSliceProjection E) (functionSpaceDiagramPoint Z) =
        (pullback.fst _ _ : RightTransformations Z E ⟶ diagramSlice E) :=
      pullback_fst_after_point_cast (diagramSliceProjection E) (diagramPoint_eq_const Z).symm
    simp only [Category.assoc, strictFiberMap, vertexFiberMap, pullback.lift_fst]
    erw [← Category.assoc, h, diagramSliceToEnd_fiber]
    rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Restrict the map over the diagram base to the strict fiber at the
supplied source and identify its target with the original end. -/
def diagramSliceToEndAt (Z : K ⟶ C) : RightTransformations Z E ⟶ comparisonEnd Z E :=
  (diagramSliceFiberIso E Z).hom ≫
    strictFiberMap (diagramSliceToEnd E) (functionSpaceDiagramPoint Z) ≫
      (endOverDiagramsFiberIso Z E).hom

/-- The restricted slice map is literally the original twisted evaluation. -/
theorem diagramSliceToEndAt_eq (Z : K ⟶ C) :
    diagramSliceToEndAt E Z = rightTransformationsToEnd Z E := by
  rw [diagramSliceToEndAt, ← Category.assoc, diagramSliceFiberIso_square, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem pointwise_diagramSliceToEnd_iff [C.Quasicategory] :
    RightFibrationPointwiseEquivalence (diagramSliceToEnd E) ↔
      ∀ Z : K ⟶ C, HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) := by
  have hp := rightFibrations_leftJoinExtensionsProjection
    (SSet.const (diagramVertex E) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C)
  have hq := rightFibrations_endOverDiagramsProjection E
  have h (Z : K ⟶ C) :
      HasSimplicialHomotopyInverse (strictFiberMap (diagramSliceToEnd E) (functionSpaceDiagramPoint Z)) ↔
        HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) := by
    let v := functionSpaceDiagramPoint Z
    let : (strictFiber (Over.mk (diagramSliceProjection E)) v).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hp v
    let : (strictFiber (Over.mk (endOverDiagramsProjection E)) (functionSpaceDiagramPoint Z)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hq v
    let : (pullback (endOverDiagramsProjection E) (functionSpaceDiagramPoint Z)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hq v
    let : (RightTransformations Z E).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (comparisonEnd Z E).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_twistedArrowProjection C) _
    let a := diagramSliceFiberIso E Z
    let b := endOverDiagramsFiberIso Z E
    have hw := diagramSliceFiberIso_square E Z
    refine ⟨fun hf ↦ hasSimplicialHomotopyInverse_of_iso_square _ _ a.inv b.hom ?_ hf,
      fun hf ↦ hasSimplicialHomotopyInverse_of_iso_square _ _ a.hom b.inv hw.symm hf⟩
    rw [← Category.id_comp (_ ≫ b.hom), ← a.inv_hom_id, Category.assoc, ← Category.assoc a.hom,
      hw, Category.assoc, b.inv_hom_id, Category.comp_id]
  constructor
  · intro hf Z
    exact (h Z).1 (hf (functionSpaceDiagramPoint Z))
  · intro hf v
    obtain ⟨Z, hv⟩ := (functionSpaceVertexEquiv K C).surjective (SSet.yonedaEquiv v)
    have hv' : functionSpaceDiagramPoint Z = v := SSet.yonedaEquiv.injective (by
      simpa only [functionSpaceDiagramPoint, Equiv.apply_symm_apply] using hv)
    exact hv' ▸ (h Z).2 (hf Z)

/-- Finality at the specified identity is equivalent to the mapping-space
end comparison being an equivalence for each supplied source diagram. -/
theorem endOverDiagrams_isFinal_iff [C.Quasicategory] :
    IsFinal (endOverDiagrams E) (SSet.yonedaEquiv (endOverDiagramsIdentity E)) ↔
      ∀ Z : K ⟶ C, HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) := by
  let p := endOverDiagramsProjection E
  let x := endIdentityVertex E
  have hp := rightFibrations_endOverDiagramsProjection E
  let : InnerFibration p := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hp)
  let : (endOverDiagrams E).Quasicategory := SSet.quasicategory_of_innerFibration p
  let f := rightFibrationSliceRepresentative p hp x
  have h₁ := isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative p hp x
  have h₂ := pointwise_iff_precompose_iso (diagramSliceIsoBaseSlice E) f
    (rightFibrations_leftJoinExtensionsProjection _)
    (rightFibrations_leftJoinExtensionsProjection _) hp
  have h₃ := pointwise_iff_of_slice_homotopy
    (rightFibrations_leftJoinExtensionsProjection _) hp
    (diagramSliceToEnd_homotopic_representative E)
  exact h₁.trans (h₂.symm.trans (h₃.trans (pointwise_diagramSliceToEnd_iff E)))

end

end HigherToposTheory.WeakExponentialLimit

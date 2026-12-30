module

public import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
public import HigherToposTheory.Chapter3.MarkedRelativeNerve
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
public import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
public import HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import all HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.RelativeNerveJoinedEdge
import HigherToposTheory.Chapter3.RelativeNerveComparisonNaturality
import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The marked relative nerve comparison with coherent unstraightening

[HTT Corollary 3.2.5.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=221)
(April 9, 2017, printed p. 203).

For a small category `C` and a diagram `F : C ⥤ MarkedSSet`, the opposite
relative-nerve comparison into coherent unstraightening preserves (and reflects)
marked edges, yielding a natural transformation
`markedRelativeNerveToCoherentUnstraighteningNat` from
`N^+_•(C)^{op}` to `Un^+_φ(•^{op})` over `N(C)^{op}`, which is the right-adjoint
mate of the comparison `α^+_C` of Remark 3.2.5.16.

When `F` is projectively fibrant (each value is a quasicategory marked at its
equivalences), both source and target are Cartesian fibrant (naturally marked
Cartesian fibrations over `N(C)^{op}`). On each strict vertex fiber `a ∈ C`,
the comparison identifies with the mate of the `Q`-realization maximum
projection at `(F.obj a).op`, which is a categorical equivalence for every
quasicategory by the point-base Quillen equivalence (HTT Lemma 3.2.3.1).
HTT Proposition 3.1.3.5 (`MarkedSSet.cartesianEquivalence_tfae`) then yields
that the comparison is a Cartesian equivalence in `(Set^+_Δ)_{/N(C)^{op}}`.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (opEdgeMap rightMappingSingular projectionMate)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

set_option backward.isDefEq.respectTransparency false

section MarkedComparison

variable {C : Type u} [SmallCategory C]

private theorem unopEdge_relativeOppositeEdge {F : C ⥤ SSet.{u}} (x : Simplex F 1) :
    MarkedSSet.unopEdge (relativeOppositeEdge x) =
      (SSet.yonedaEquiv (X := relativeNerve F) (n := ⦋1⦌)).symm x := by
  apply SSet.yonedaEquiv.injective
  rw [MarkedSSet.yonedaEquiv_unopEdge, relativeOppositeEdge, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem mem_marked_transport {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) {x y : B} (h : x = y)
    (e : (Δ[1] : SSet.{u}) ⟶ G.diagram.presheaf.value x) :
    e ∈ G.marked x ↔ e ≫ eqToHom (congrArg G.diagram.presheaf.value h) ∈ G.marked y := by
  subst y
  simp only [eqToHom_refl, Category.comp_id]

/-- An edge of the opposite marked relative nerve is marked if and only if its
image in marked coherent unstraightening is marked. -/
theorem mem_markedRelativeNerve_op_iff_coherentMarkedUnstraightening
    (F : C ⥤ MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeNerve (F ⋙ MarkedSSet.forget)).op) :
    e ∈ (markedRelativeNerve F).op.marked ↔
      e ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ∈
        (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C)
          (ordinaryOppositeMarkedPresheaf F)).left.marked := by
  let F₀ := F ⋙ MarkedSSet.forget
  let x : Simplex F₀ 1 := SSet.opObjEquiv (SSet.yonedaEquiv e)
  have he : e = relativeOppositeEdge x := by
    apply SSet.yonedaEquiv.injective
    rw [relativeOppositeEdge, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [he, MarkedSSet.mem_op_marked_iff, unopEdge_relativeOppositeEdge,
    mem_markedRelativeNerve_iff, mem_coherentMarkedUnstraightening_iff]
  have hy : SSet.yonedaEquiv ((SSet.yonedaEquiv (X := relativeNerve F₀) (n := ⦋1⦌)).symm x) = x :=
    Equiv.apply_symm_apply _ x
  change (SSet.yonedaEquiv ((SSet.yonedaEquiv (X := relativeNerve F₀) (n := ⦋1⦌)).symm x)).value 1 ∈
      (F.obj ((SSet.yonedaEquiv ((SSet.yonedaEquiv (X := relativeNerve F₀) (n := ⦋1⦌)).symm x)).base.obj 1)).marked ↔ _
  rw [hy]
  have hjoin := relativeNerveJoinedEdge_eq (F := F₀) x
  have htr := mem_marked_transport (ordinaryOppositeMarkedPresheaf F)
    (relativeNerveJoinedEdge_label (F := F₀) x)
    (coherentUnstraighteningJoinedEdge (ordinaryOppositeAugmentation C)
      (ordinaryOppositePresheafDiagram F₀)
      (relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening F₀).left))
  erw [htr]
  change x.value 1 ∈ (F.obj (x.base.obj 1)).marked ↔
    coherentUnstraighteningJoinedEdge (ordinaryOppositeAugmentation C)
      (ordinaryOppositePresheafDiagram F₀)
      (relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening F₀).left) ≫
      eqToHom (congrArg (ordinaryOppositePresheaf F₀).value
        (relativeNerveJoinedEdge_label (F := F₀) x)) ∈ (F.obj (x.base.obj 1)).op.marked
  rw [hjoin, MarkedSSet.mem_op_marked_iff, MarkedSSet.unopEdge_opEdgeMap]

/-- The marked comparison from the opposite marked relative nerve to marked
coherent unstraightening over `N(C)^{op}`. -/
@[expose] def markedRelativeNerveToCoherentUnstraightening (F : C ⥤ MarkedSSet.{u}) :
    (MarkedSSet.oppositeOver (nerve C)).obj (markedRelativeNerveFunctor.obj F) ⟶
      (coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C)).obj
        (ordinaryOppositeMarkedPresheaf F) :=
  Over.homMk
    { hom := (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left
      map_mem := fun {e} he ↦
        (mem_markedRelativeNerve_op_iff_coherentMarkedUnstraightening F e).1 he }
    (MarkedSSet.hom_ext (by
      change (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ≫
        (ordinaryOppositeUnstraightening (F ⋙ MarkedSSet.forget)).hom =
          opFunctor.map (relativeNerveProjection (F ⋙ MarkedSSet.forget)) ≫ 𝟙 _
      rw [Category.comp_id]
      exact Over.w (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget))))

/-- Forgetting markings recovers the unmarked comparison `relativeNerveToCoherentUnstraightening`. -/
@[simp]
theorem markedRelativeNerveToCoherentUnstraightening_left_hom (F : C ⥤ MarkedSSet.{u}) :
    (markedRelativeNerveToCoherentUnstraightening F).left.hom =
      (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left :=
  rfl

/-- Naturality of the marked relative-nerve comparison in the marked diagram `F`. -/
def markedRelativeNerveToCoherentUnstraighteningNat (C : Type u) [SmallCategory C] :
    markedRelativeNerveFunctor (C := C) ⋙ MarkedSSet.oppositeOver (nerve C) ⟶
      ordinaryOppositeMarkedPresheafFunctor C ⋙
        coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C) where
  app F := markedRelativeNerveToCoherentUnstraightening F
  naturality {F G} η := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have hn := congrArg Over.Hom.left
      (relativeNerveToCoherentUnstraightening_naturality
        (Functor.whiskerRight η MarkedSSet.forget)
        (ordinaryOppositeMarkedPresheafMap η).hom
        (fun c ↦ ordinaryOppositePresheafMap_component (Functor.whiskerRight η MarkedSSet.forget) c))
    exact hn.symm

/-- The left-adjoint comparison `α^+_C : St^+_φ(•^{op}) ⟶ F^+_•(C)^{op}` of
HTT Remark 3.2.5.16, obtained as the mate of `markedRelativeNerveToCoherentUnstraighteningNat`. -/
def markedRelativeNerveStraighteningComparison (C : Type u) [SmallCategory C] :
    MarkedSSet.oppositeOver (nerve C) ⋙
        coherentMarkedStraighteningFunctor (ordinaryOppositeAugmentation C) ⟶
      markedLeftAdjointFunctor (C := C) ⋙ ordinaryOppositeMarkedPresheafFunctor C where
  app X :=
    ((coherentMarkedStraighteningAdjunction (ordinaryOppositeAugmentation C)).homEquiv _ _).symm
      ((MarkedSSet.oppositeOver (nerve C)).map (markedAdjunction.unit.app X) ≫
        markedRelativeNerveToCoherentUnstraightening (markedLeftAdjointFunctor.obj X))
  naturality {X Y} f := by
    let φ := ordinaryOppositeAugmentation C
    let adj := coherentMarkedStraighteningAdjunction φ
    let O := MarkedSSet.oppositeOver (nerve C)
    let L := markedLeftAdjointFunctor (C := C)
    let N := markedRelativeNerveFunctor (C := C)
    let P := ordinaryOppositeMarkedPresheafFunctor C
    apply (adj.homEquiv (O.obj X) (P.obj (L.obj Y))).injective
    have hl := adj.homEquiv_naturality_left (O.map f)
      ((adj.homEquiv (O.obj Y) (P.obj (L.obj Y))).symm
        (O.map (markedAdjunction.unit.app Y) ≫ markedRelativeNerveToCoherentUnstraightening (L.obj Y)))
    have hr := adj.homEquiv_naturality_right
      ((adj.homEquiv (O.obj X) (P.obj (L.obj X))).symm
        (O.map (markedAdjunction.unit.app X) ≫ markedRelativeNerveToCoherentUnstraightening (L.obj X)))
      (P.map (L.map f))
    rw [Equiv.apply_symm_apply] at hl hr
    refine hl.trans (Eq.trans ?_ hr.symm)
    have hnat := (markedRelativeNerveToCoherentUnstraighteningNat C).naturality (L.map f)
    change O.map (N.map (L.map f)) ≫ markedRelativeNerveToCoherentUnstraightening (L.obj Y) =
      markedRelativeNerveToCoherentUnstraightening (L.obj X) ≫
        (coherentMarkedUnstraighteningFunctor φ).map (P.map (L.map f)) at hnat
    rw [Category.assoc, ← hnat, ← Category.assoc, ← O.map_comp]
    rw [← Category.assoc, ← O.map_comp]
    congr 2
    exact markedAdjunction.unit.naturality f

/-- `markedRelativeNerveToCoherentUnstraightening F` is the right-adjoint morphism
induced by `α^+_C` (`markedRelativeNerveStraighteningComparison`). -/
theorem markedRelativeNerveToCoherentUnstraightening_eq_mate (F : C ⥤ MarkedSSet.{u}) :
    markedRelativeNerveToCoherentUnstraightening F =
      (coherentMarkedStraighteningAdjunction (ordinaryOppositeAugmentation C)).homEquiv _ _
        ((markedRelativeNerveStraighteningComparison C).app (markedRelativeNerveFunctor.obj F) ≫
          (ordinaryOppositeMarkedPresheafFunctor C).map (markedAdjunction.counit.app F)) := by
  let φ := ordinaryOppositeAugmentation C
  let adj := coherentMarkedStraighteningAdjunction φ
  let O := MarkedSSet.oppositeOver (nerve C)
  let N := markedRelativeNerveFunctor (C := C)
  let P := ordinaryOppositeMarkedPresheafFunctor C
  have hr := adj.homEquiv_naturality_right
    ((markedRelativeNerveStraighteningComparison C).app (N.obj F))
    (P.map (markedAdjunction.counit.app F))
  refine Eq.trans ?_ hr.symm
  dsimp only [markedRelativeNerveStraighteningComparison]
  rw [Equiv.apply_symm_apply, Category.assoc]
  have hnat := (markedRelativeNerveToCoherentUnstraighteningNat C).naturality
    (markedAdjunction.counit.app F)
  change O.map (N.map (markedAdjunction.counit.app F)) ≫
      markedRelativeNerveToCoherentUnstraightening F =
    markedRelativeNerveToCoherentUnstraightening _ ≫
      (coherentMarkedUnstraighteningFunctor φ).map (P.map (markedAdjunction.counit.app F)) at hnat
  have htri : markedAdjunction.unit.app (N.obj F) ≫ N.map (markedAdjunction.counit.app F) =
      𝟙 (N.obj F) := markedAdjunction.right_triangle_components F
  erw [← hnat, ← Category.assoc, ← O.map_comp, htri, O.map_id, Category.id_comp]

end MarkedComparison

section PointFiberEquivalence

private abbrev B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u})
local notation "b₀" => straighteningPointObject

private def pointEvalUnderlying : SimplicialPresheafDiagram B₀.{u} ⥤ SSet.{u} where
  obj F := F.presheaf.value b₀
  map a := SimplicialPresheafDiagram.component a b₀
  map_id F := SimplicialPresheafDiagram.component_id F b₀
  map_comp f g := SimplicialPresheafDiagram.component_comp f g b₀

private def pointConstUnderlying : SSet.{u} ⥤ SimplicialPresheafDiagram B₀.{u} where
  obj X := ⟨SimplicialPresheaf.const B₀.{u} X⟩
  map f := (pointConstantMapData (MarkedSSet.flat.map f)).val.hom
  map_id X := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change _ = SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_id]
    exact (pointConstantMapData (MarkedSSet.flat.map (𝟙 X))).property x
  map_comp f g := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact ((pointConstantMapData (MarkedSSet.flat.map (f ≫ g))).property x).trans
      (((SimplicialPresheafDiagram.component_comp _ _ x).trans
        (congrArg₂ (· ≫ ·) ((pointConstantMapData (MarkedSSet.flat.map f)).property x)
          ((pointConstantMapData (MarkedSSet.flat.map g)).property x))).symm)

private def pointEvalAssembleUnderlying {F : SimplicialPresheafDiagram B₀.{u}} {X : SSet.{u}}
    (f : F.presheaf.value b₀ ⟶ X) : F ⟶ pointConstUnderlying.obj X :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ eqToHom (congrArg F.presheaf.value (pointObject_unique x)) ≫ f)
    (fun x y ↦ by
      have hx := pointObject_unique x
      have hy := pointObject_unique y
      subst x
      subst y
      change F.presheaf.action b₀ b₀ ≫ (eqToHom rfl ≫ f) =
        MonoidalCategory.whiskerLeft (EnrichedCategory.Hom b₀ b₀) (eqToHom rfl ≫ f) ≫
          (SimplicialPresheaf.const B₀.{u} X).action b₀ b₀
      rw [pointAction_eq_snd, SimplicialPresheaf.const_action]
      exact (CartesianMonoidalCategory.whiskerLeft_snd (EnrichedCategory.Hom b₀ b₀) _).symm)

private theorem pointEvalAssembleUnderlying_component {F : SimplicialPresheafDiagram B₀.{u}}
    {X : SSet.{u}} (f : F.presheaf.value b₀ ⟶ X) (x : B₀.{u}) :
    SimplicialPresheafDiagram.component (pointEvalAssembleUnderlying f) x =
      eqToHom (congrArg F.presheaf.value (pointObject_unique x)) ≫ f :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private def pointEvalUnderlyingAdjunction :
    pointEvalUnderlying.{u} ⊣ pointConstUnderlying.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun F X ↦ {
      toFun := pointEvalAssembleUnderlying
      invFun := fun a ↦ SimplicialPresheafDiagram.component a b₀
      left_inv := fun f ↦ by
        change SimplicialPresheafDiagram.component (pointEvalAssembleUnderlying f) b₀ = f
        rw [pointEvalAssembleUnderlying_component]
        simp
      right_inv := fun a ↦ by
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        have hx := pointObject_unique x
        subst x
        erw [pointEvalAssembleUnderlying_component] }
    homEquiv_naturality_left_symm := fun f g ↦ SimplicialPresheafDiagram.component_comp f g b₀
    homEquiv_naturality_right := fun {F X Y} f g ↦ by
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      change SimplicialPresheafDiagram.component (pointEvalAssembleUnderlying (f ≫ g)) x =
        SimplicialPresheafDiagram.component
          (pointEvalAssembleUnderlying f ≫ (pointConstantMapData (MarkedSSet.flat.map g)).val.hom) x
      rw [SimplicialPresheafDiagram.component_comp]
      erw [pointEvalAssembleUnderlying_component, pointEvalAssembleUnderlying_component,
        (pointConstantMapData (MarkedSSet.flat.map g)).property x, Category.assoc] }

private def ssetOverPointFunctor : SSet.{u} ⥤ Over (straighteningBasePoint : SSet.{u}) where
  obj X := Over.mk (straighteningToPoint X)
  map f := Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _)
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

private def ssetOverPointAdjunction :
    ssetOverPointFunctor.{u} ⊣ Over.forget (straighteningBasePoint : SSet.{u}) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ ↦ {
      toFun := fun f ↦ f.left
      invFun := fun f ↦ Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _)
      left_inv := fun _ ↦ Over.OverMorphism.ext rfl
      right_inv := fun _ ↦ rfl }
    homEquiv_naturality_left_symm := fun _ _ ↦ Over.OverMorphism.ext rfl
    homEquiv_naturality_right := fun _ _ ↦ rfl }

private def pointUnderlyingStraighteningFunctor : SSet.{u} ⥤ SSet.{u} :=
  ssetOverPointFunctor ⋙ coherentStraighteningFunctor straighteningPointIdentity ⋙
    pointEvalUnderlying

private def pointUnderlyingUnstraighteningFunctor : SSet.{u} ⥤ SSet.{u} :=
  pointConstUnderlying ⋙ coherentUnstraighteningFunctor straighteningPointIdentity ⋙
    Over.forget straighteningBasePoint

private def pointUnderlyingAdjunction :
    pointUnderlyingStraighteningFunctor.{u} ⊣ pointUnderlyingUnstraighteningFunctor.{u} :=
  ssetOverPointAdjunction.comp
    ((coherentStraighteningAdjunction straighteningPointIdentity).comp
      pointEvalUnderlyingAdjunction)

private def pointQFunctorIso :
    pointUnderlyingStraighteningFunctor.{u} ≅ rightMappingRealization.{u} :=
  NatIso.ofComponents pointQIso (fun f ↦ pointQIso_naturality f)

private def pointUnstraighteningSingularIso :
    pointUnderlyingUnstraighteningFunctor.{u} ≅
      rightMappingSingular coherentRealizationObjectsIso :=
  pointUnderlyingAdjunction.rightAdjointUniq
    (coherentRightMappingAdjunction.ofNatIsoLeft pointQFunctorIso.symm)

private theorem pointUnderlyingAdjunction_homEquiv_eq_marked (M N : MarkedSSet.{u})
    (a : markedPointStraighteningFunctor.obj M ⟶ N) :
    (markedPointStraighteningAdjunction.homEquiv M N a).hom =
      pointUnderlyingAdjunction.homEquiv M.obj N.obj a.hom := by
  have h1 : markedPointStraighteningAdjunction.homEquiv M N a =
      ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv
        (MarkedSSet.overPointFunctor.obj M) (pointConstant.obj N)
        (pointEvaluationAssemble a)).left := by
    change ((markedOverPointAdjunction.comp
      ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).comp
        pointEvaluationAdjunction)).ofNatIsoLeft pointStraighteningIso).homEquiv M N a = _
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
    change (markedOverPointAdjunction.comp
      ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).comp
        pointEvaluationAdjunction)).homEquiv M N (𝟙 _ ≫ a) = _
    rw [Category.id_comp, Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    rfl
  rw [h1]
  have h2 := congrArg Over.Hom.left
    (coherentMarkedStraighteningAdjunction_homEquiv_forget straighteningPointIdentity
      (MarkedSSet.overPointFunctor.obj M) (pointConstant.obj N) (pointEvaluationAssemble a))
  change ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv
      (MarkedSSet.overPointFunctor.obj M) (pointConstant.obj N) (pointEvaluationAssemble a)).left.hom =
    ((coherentStraighteningAdjunction straighteningPointIdentity).homEquiv
      (ssetOverPointFunctor.obj M.obj) (pointConstUnderlying.obj N.obj)
      (pointEvaluationAssemble a).hom).left at h2
  rw [h2]
  have ha : (pointEvaluationAssemble a).hom = pointEvalAssembleUnderlying a.hom := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [pointEvaluationAssemble_component, pointEvalAssembleUnderlying_component]
    have hx := pointObject_unique x
    subst x
    simp [pointEvaluationMap]
  rw [ha]
  change _ = (ssetOverPointAdjunction.comp
    ((coherentStraighteningAdjunction straighteningPointIdentity).comp
      pointEvalUnderlyingAdjunction)).homEquiv M.obj N.obj a.hom
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  rfl

private theorem markedPointStraighteningComparison_mate_hom (M : MarkedSSet.{u}) :
    (markedPointStraighteningAdjunction.homEquiv M M
        (markedPointStraighteningComparison M)).hom ≫
      pointUnstraighteningSingularIso.hom.app M.obj =
    (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app M.obj := by
  rw [pointUnderlyingAdjunction_homEquiv_eq_marked]
  let adj₁ := pointUnderlyingAdjunction.{u}
  let adj₂ := coherentRightMappingAdjunction.ofNatIsoLeft pointQFunctorIso.symm
  have huniq : adj₁.homEquiv M.obj M.obj (markedPointStraighteningComparison M).hom ≫
      (adj₁.rightAdjointUniq adj₂).hom.app M.obj =
    adj₂.homEquiv M.obj M.obj (markedPointStraighteningComparison M).hom := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc]
    have hnat := (adj₁.rightAdjointUniq adj₂).hom.naturality (markedPointStraighteningComparison M).hom
    rw [hnat, ← Category.assoc]
    congr 1
    exact adj₁.unit_rightAdjointUniq_hom_app adj₂ M.obj
  refine huniq.trans ?_
  change (coherentRightMappingAdjunction.ofNatIsoLeft pointQFunctorIso.symm).homEquiv M.obj M.obj
      (markedPointStraighteningComparison M).hom = _
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
  change coherentRightMappingAdjunction.homEquiv M.obj M.obj
      ((pointQIso M.obj).inv ≫ (markedPointStraighteningComparison M).hom) = _
  rw [markedPointStraighteningComparison_hom, Iso.inv_hom_id_assoc]
  rfl

private theorem isCategoricalEquivalence_of_absoluteCartesianEquivalence_fibrant
    {M N : MarkedSSet.{u}} (f : M ⟶ N)
    (hf : MarkedSSet.absoluteCartesianEquivalences f)
    (hM : MarkedSSet.markedAnodyne.rlp (MarkedSSet.overPointFunctor.obj M).hom)
    (hN : MarkedSSet.markedAnodyne.rlp (MarkedSSet.overPointFunctor.obj N).hom) :
    SimplicialMap.IsCategoricalEquivalence f.hom := by
  let p : M.obj ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from M.obj
  let q : N.obj ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from N.obj
  obtain ⟨hp, hMp⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural M p).1 hM
  obtain ⟨hq, hNq⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural N q).1 hN
  let M' := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let N' := MarkedSSetOver.mk (MarkedSSet.natural q hq) q
  let eM : MarkedSSet.overPointFunctor.obj M ≅ M' :=
    Over.isoMk (eqToIso hMp) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let eN : MarkedSSet.overPointFunctor.obj N ≅ N' :=
    Over.isoMk (eqToIso hNq) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let g : M' ⟶ N' := eM.inv ≫ MarkedSSet.overPointFunctor.map f ≫ eN.hom
  have hg : MarkedSSet.IsCartesianEquivalence g :=
    (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eM.inv)
      ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hf
        (MarkedSSet.isCartesianEquivalence_of_isIso eN.hom))
  have hfibAll : ∀ s : (Δ[0] : SSet.{u}) ⟶ Δ[0],
      SimplicialMap.IsCategoricalEquivalence
        (baseChangeMap (r := g.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w g)) s) :=
    ((MarkedSSet.cartesianEquivalence_tfae hp hq g).out 1 3).1 hg
  have hfib := hfibAll (𝟙 (Δ[0] : SSet.{u}))
  have heM : eM.inv.left.hom = 𝟙 M.obj := by
    change MarkedSSet.forget.map (eqToHom hMp.symm) = 𝟙 M.obj
    rw [eqToHom_map]
    rfl
  have heN : eN.hom.left.hom = 𝟙 N.obj := by
    change MarkedSSet.forget.map (eqToHom hNq) = 𝟙 N.obj
    rw [eqToHom_map]
    rfl
  have hghom : g.left.hom = f.hom := by
    change eM.inv.left.hom ≫ f.hom ≫ eN.hom.left.hom = f.hom
    erw [heM, heN, Category.id_comp, Category.comp_id]
  let iM : pullback p (𝟙 (Δ[0] : SSet.{u})) ≅ M.obj := asIso (pullback.fst p (𝟙 _))
  let iN : pullback q (𝟙 (Δ[0] : SSet.{u})) ≅ N.obj := asIso (pullback.fst q (𝟙 _))
  have hsq : baseChangeMap (r := g.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w g)) (𝟙 _) ≫
      iN.hom = iM.hom ≫ f.hom := by
    change baseChangeMap _ _ ≫ pullback.fst q (𝟙 _) = pullback.fst p (𝟙 _) ≫ f.hom
    rw [baseChangeMap_fst, hghom]
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply SSet.categoricalEquivalences.of_precomp iM.hom _
    (MorphismProperty.of_isIso SSet.categoricalEquivalences _)
  rw [← hsq]
  exact SSet.categoricalEquivalences.comp_mem _ _
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hfib)
    (MorphismProperty.of_isIso SSet.categoricalEquivalences _)

/-- For any quasicategory `Q`, the mate of the `Q`-realization maximum projection
`Q ⟶ rightMappingSingular.obj Q` is a categorical equivalence. -/
theorem isCategoricalEquivalence_projectionMate_of_quasicategory
    (Q : SSet.{u}) [Q.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence
      ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app Q) := by
  obtain ⟨Mod, hC, hW, _, hA, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := Mod
  have hQAdj := isQuillenAdjunction_markedPointStraightening hC hW
  let : hQAdj.leftDerived.IsEquivalence :=
    Functor.isEquivalence_of_iso (markedPointStraightening_leftDerivedIso hC hW).symm
  let p : Q ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from Q
  have hp : IsCartesianFibration p := MarkedSSet.isCartesianFibration_toPoint Q
  let M : MarkedSSet.{u} := MarkedSSet.natural p hp
  have hMrlp : MarkedSSet.markedAnodyne.rlp (MarkedSSet.overPointFunctor.obj M).hom := by
    have heq : (MarkedSSet.overPointFunctor.obj M).hom = MarkedSSet.naturalHom p hp :=
      MarkedSSet.isTerminalSharpPoint.hom_ext _ _
    rw [heq]
    exact MarkedSSet.rlp_markedAnodyne_naturalHom hp
  let : IsFibrant M := (hA M).2 ((MarkedSSet.rlp_overPointFunctor_iff_naturallyMarked M).1 hMrlp)
  let : IsCofibrant M := by
    rw [isCofibrant_iff, cofibration_iff, hC, MarkedSSet.cofibrations_iff]
    let : MarkedSSet.forget.{u}.IsLeftAdjoint := MarkedSSet.sharpAdjunction.isLeftAdjoint
    have hInit : IsInitial (MarkedSSet.forget.obj (⊥_ MarkedSSet.{u})) :=
      initialIsInitial.isInitialObj MarkedSSet.forget
    let eInit : (⊥_ MarkedSSet.{u}).obj ≅ ⊥_ SSet.{u} := hInit.uniqueUpToIso initialIsInitial
    have hfac : (initial.to M).hom = eInit.hom ≫ initial.to M.obj := hInit.hom_ext _ _
    have hmono : Mono (initial.to M.obj) := by
      constructor
      intro Z f g _
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      have hE : IsInitial ((⊥_ SSet.{u}).obj d) :=
        initialIsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
      exact PEmpty.elim (hE.to PEmpty (f.app d z))
    rw [hfac]
    exact mono_comp eInit.hom (initial.to M.obj)
  let : IsFibrant (markedPointUnstraighteningFunctor.obj M) := by
    have ht : Fibration (markedPointUnstraighteningFunctor.map (terminal.from M)) := by
      rw [fibration_iff, ← trivialCofibrations_rlp]
      intro A B i hi
      have hLi := (mem_trivialCofibrations_iff _).1 (hQAdj.map_trivialCofibration i hi)
      let : Cofibration (markedPointStraighteningFunctor.map i) := hLi.1
      let : WeakEquivalence (markedPointStraighteningFunctor.map i) := hLi.2
      exact (markedPointStraighteningAdjunction.hasLiftingProperty_iff i (terminal.from M)).1
        inferInstance
    let : Fibration (markedPointUnstraighteningFunctor.map (terminal.from M)) := ht
    let : markedPointUnstraighteningFunctor.{u}.IsRightAdjoint :=
      markedPointStraighteningAdjunction.isRightAdjoint
    exact (isFibrant_iff_of_isTerminal (markedPointUnstraighteningFunctor.map (terminal.from M))
      (terminalIsTerminal.isTerminalObj markedPointUnstraighteningFunctor (⊤_ MarkedSSet.{u}))).2
      inferInstance
  have hNrlp : MarkedSSet.markedAnodyne.rlp
      (MarkedSSet.overPointFunctor.obj (markedPointUnstraighteningFunctor.obj M)).hom :=
    (MarkedSSet.rlp_overPointFunctor_iff_naturallyMarked _).2 ((hA _).1 inferInstance)
  let μ := markedPointStraighteningAdjunction.homEquiv M M (markedPointStraighteningComparison M)
  have hμW : WeakEquivalence μ := by
    have hcrit := hQAdj.left_isEquivalence_iff_criterion.1 inferInstance M M μ
    rw [hcrit, Equiv.symm_apply_apply, weakEquivalence_iff, hW]
    exact markedPointStraighteningComparison_cartesianEquivalence M
  have hμAbs : MarkedSSet.absoluteCartesianEquivalences μ := by
    rwa [weakEquivalence_iff, hW] at hμW
  have hμCat := isCategoricalEquivalence_of_absoluteCartesianEquivalence_fibrant μ hμAbs hMrlp hNrlp
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  change SSet.categoricalEquivalences
    ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app M.obj)
  rw [← markedPointStraighteningComparison_mate_hom M]
  exact SSet.categoricalEquivalences.comp_mem _ _
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hμCat)
    (MorphismProperty.of_isIso _ _)

end PointFiberEquivalence

section Fibrancy

variable {C : Type u} [SmallCategory C]

private def terminalMarkedPresheaf (B : SmallSimplicialCategory.{u}) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨SimplicialPresheaf.const B (Δ[0] : SSet.{u})⟩
  marked _ := Set.univ
  const_mem _ _ := trivial
  action_mem _ _ _ := trivial

private def isTerminalTerminalMarkedPresheaf (B : SmallSimplicialCategory.{u}) :
    IsTerminal (terminalMarkedPresheaf B) :=
  IsTerminal.ofUniqueHom
    (fun F ↦
      ⟨SimplicialPresheaf.Transformation.ofAction
        (fun x ↦ stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value x))
        (fun _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _),
        fun _ _ _ ↦ trivial⟩)
    (fun F a ↦ by
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem invStruct_op_iff_of_marked {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (MarkedSSet.unopEdge e))).InvStruct ↔
      Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  rw [MarkedSSet.yonedaEquiv_unopEdge]
  exact MarkedSSet.invStruct_unop_iff (SSet.yonedaEquiv e)

/-- For a projectively fibrant marked diagram `F`, the marked coherent
unstraightening of `F^{op}` lifts against all marked anodyne maps. -/
theorem rlp_markedAnodyne_coherentMarkedUnstraightening_ordinaryOpposite
    (F : C ⥤ MarkedSSet.{u})
    (hQ : ∀ c, (F.obj c).obj.Quasicategory)
    (hM : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    MarkedSSet.markedAnodyne.rlp
      ((coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C)).obj
        (ordinaryOppositeMarkedPresheaf F)).hom := by
  let B := OrdinaryOppositeBase C
  let φ := ordinaryOppositeAugmentation C
  let G := ordinaryOppositeMarkedPresheaf F
  let T := terminalMarkedPresheaf B
  let hT := isTerminalTerminalMarkedPresheaf B
  let t : G ⟶ T := hT.from G
  obtain ⟨Mod, _, _, hF, hA, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := Mod
  have ht : MarkedSimplicialPresheafDiagram.projectiveFibrations B t := by
    intro x
    let c : C := (show Cᵒᵖ from x).unop
    let : (F.obj c).obj.Quasicategory := hQ c
    have hFib : IsFibrant (F.obj c).op := (hA _).2
      ⟨HigherToposTheory.quasicategory_op, fun e ↦
        (hM c (MarkedSSet.unopEdge e)).trans (invStruct_op_iff_of_marked e)⟩
    have hrlp : (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
        (terminal.from (F.obj c).op) := by
      rw [← hF, ← fibration_iff]
      exact hFib
    have hrlp' : (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
        (terminal.from (F.obj c).op) := by
      rwa [inf_comm]
    let eIso : (⊤_ MarkedSSet.{u}) ≅ T.value x :=
      terminalIsTerminal.uniqueUpToIso MarkedSSet.isTerminalSharpPoint
    have hcomp : MarkedSimplicialPresheafDiagram.component t x =
        terminal.from (F.obj c).op ≫ eIso.hom :=
      MarkedSSet.isTerminalSharpPoint.hom_ext _ _
    rw [hcomp]
    exact ((MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp.cancel_right_of_respectsIso
      _ eIso.hom).2 hrlp'
  let R := coherentMarkedUnstraighteningFunctor φ
  let : R.IsRightAdjoint := (coherentMarkedStraighteningAdjunction φ).isRightAdjoint
  have hRT : IsTerminal (R.obj T) := hT.isTerminalObj R
  let topOver : MarkedSSetOver (nerve C).op := Over.mk (𝟙 (MarkedSSet.sharp.obj (nerve C).op))
  have hTop : IsTerminal topOver := Over.mkIdTerminal
  let eTop : R.obj T ≅ topOver := hRT.uniqueUpToIso hTop
  have hmap : (R.map t).left ≫ eTop.hom.left = (R.obj G).hom := by
    have h : R.map t ≫ eTop.hom = hTop.from (R.obj G) := hTop.hom_ext _ _
    have hw := Over.w (hTop.from (R.obj G))
    change (hTop.from (R.obj G)).left ≫ 𝟙 _ = (R.obj G).hom at hw
    rw [Category.comp_id] at hw
    exact (congrArg Over.Hom.left h).trans hw
  rw [← hmap]
  apply (MarkedSSet.markedAnodyne.rlp.cancel_right_of_respectsIso _ eTop.hom.left).2
  intro U V j hj
  constructor
  intro a b sq
  let bOver : MarkedSSetOver (nerve C).op := Over.mk (b ≫ (R.obj T).hom)
  let aOver : MarkedSSetOver (nerve C).op := Over.mk (j ≫ b ≫ (R.obj T).hom)
  let jOver : aOver ⟶ bOver := Over.homMk j rfl
  have hwA : a ≫ (R.obj G).hom = j ≫ b ≫ (R.obj T).hom := by
    rw [← Over.w (R.map t), ← Category.assoc, sq.w, Category.assoc]
  let sqOver : CommSq (Over.homMk a hwA) jOver (R.map t) (Over.homMk b rfl) :=
    ⟨Over.OverMorphism.ext sq.w⟩
  have hLiftOver : HasLiftingProperty jOver (R.map t) :=
    ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff jOver t).1
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ jOver hj t ht)
  obtain ⟨l⟩ := (hLiftOver.sq_hasLift sqOver).exists_lift
  exact ⟨⟨l.l.left, congrArg Over.Hom.left l.fac_left, congrArg Over.Hom.left l.fac_right⟩⟩

end Fibrancy

section Corollary32520

variable {C : Type u} [SmallCategory C]

private theorem actualFiberMap_comp_sourceIso_public (F : C ⥤ SSet.{u}) (a : C) :
    (ordinaryOppositeRelativeNerveFiberIso F a).hom ≫
      baseChangeMap (Over.w (relativeNerveToCoherentUnstraightening F))
        (ordinaryOppositeNervePoint a) =
      relativeNerveCoherentFiberMap F a := by
  apply pullback.hom_ext
  · erw [Category.assoc, baseChangeMap_fst, ← Category.assoc,
      ordinaryOppositeRelativeNerveFiberIso_hom_fst, relativeNerveCoherentFiberMap_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **HTT Corollary 3.2.5.20.** For a small category `C` and a projectively fibrant
marked diagram `F : C ⥤ MarkedSSet` (each value is a quasicategory marked at its
equivalences), the natural comparison induced by `α^+_C`
`N^+_F(C)^{op} ⟶ Un^+_φ(F^{op})` is a Cartesian equivalence over `N(C)^{op}`. -/
theorem isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening
    (F : C ⥤ MarkedSSet.{u})
    (hQ : ∀ c, (F.obj c).obj.Quasicategory)
    (hM : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    MarkedSSet.IsCartesianEquivalence (markedRelativeNerveToCoherentUnstraightening F) := by
  let F₀ := F ⋙ MarkedSSet.forget
  let X := (MarkedSSet.oppositeOver (nerve C)).obj (markedRelativeNerveFunctor.obj F)
  let Y := (coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C)).obj
    (ordinaryOppositeMarkedPresheaf F)
  let m : X ⟶ Y := markedRelativeNerveToCoherentUnstraightening F
  have hXrlp : MarkedSSet.markedAnodyne.rlp X.hom :=
    (MarkedSSet.markedAnodyne.rlp.cancel_right_of_respectsIso _
      (MarkedSSet.sharpOppositeIso (nerve C)).hom).2
      (rlp_op_markedRelativeNerveProjection F hQ hM)
  have hYrlp : MarkedSSet.markedAnodyne.rlp Y.hom :=
    rlp_markedAnodyne_coherentMarkedUnstraightening_ordinaryOpposite F hQ hM
  obtain ⟨hp, hXp⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hXrlp
  obtain ⟨hq, hYq⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hYrlp
  let X' := MarkedSSetOver.mk (MarkedSSet.natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hq) Y.hom.hom
  let eX : X ≅ X' := Over.isoMk (eqToIso hXp) (by
    apply MarkedSSet.hom_ext
    have hu : (eqToHom hXp).hom = 𝟙 X.left.obj := by
      change MarkedSSet.forget.map (eqToHom hXp) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hXp).hom ≫ X.hom.hom = X.hom.hom
    rw [hu, Category.id_comp])
  let eY : Y ≅ Y' := Over.isoMk (eqToIso hYq) (by
    apply MarkedSSet.hom_ext
    have hu : (eqToHom hYq).hom = 𝟙 Y.left.obj := by
      change MarkedSSet.forget.map (eqToHom hYq) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hYq).hom ≫ Y.hom.hom = Y.hom.hom
    rw [hu, Category.id_comp])
  let m' : X' ⟶ Y' := eX.inv ≫ m ≫ eY.hom
  have hm' : MarkedSSet.IsCartesianEquivalence m' := by
    refine ((MarkedSSet.cartesianEquivalence_tfae hp hq m').out 3 1).1 fun s ↦ ?_
    let a : C := nerveEquiv (SSet.opObjEquiv (SSet.yonedaEquiv s))
    have hs : s = ordinaryOppositeNervePoint a := by
      apply SSet.yonedaEquiv.injective
      exact (congrArg SSet.opObjEquiv.symm
        ((nerveEquiv (C := C)).symm_apply_apply (SSet.opObjEquiv (SSet.yonedaEquiv s)))).symm.trans
        (SSet.yonedaEquiv_const _).symm
    rw [hs]
    have heX : eX.inv.left.hom = 𝟙 X.left.obj := by
      change MarkedSSet.forget.map (eqToHom hXp.symm) = _
      rw [eqToHom_map]
      rfl
    have heY : eY.hom.left.hom = 𝟙 Y.left.obj := by
      change MarkedSSet.forget.map (eqToHom hYq) = _
      rw [eqToHom_map]
      rfl
    have hm'hom : m'.left.hom = (relativeNerveToCoherentUnstraightening F₀).left := by
      change eX.inv.left.hom ≫ (relativeNerveToCoherentUnstraightening F₀).left ≫ eY.hom.left.hom = _
      erw [heX, heY, Category.id_comp, Category.comp_id]
    have hXhom : X'.hom.hom = opFunctor.map (relativeNerveProjection F₀) :=
      Category.comp_id _
    let iX : pullback X'.hom.hom (ordinaryOppositeNervePoint a) ≅
        pullback (opFunctor.map (relativeNerveProjection F₀)) (ordinaryOppositeNervePoint a) :=
      pullback.congrHom hXhom rfl
    have hfst : iX.hom ≫ pullback.fst (opFunctor.map (relativeNerveProjection F₀))
        (ordinaryOppositeNervePoint a) =
        pullback.fst X'.hom.hom (ordinaryOppositeNervePoint a) := by
      simp [iX]
    have hsnd : iX.hom ≫ pullback.snd (opFunctor.map (relativeNerveProjection F₀))
        (ordinaryOppositeNervePoint a) =
        pullback.snd X'.hom.hom (ordinaryOppositeNervePoint a) := by
      simp [iX]
    have hbc : baseChangeMap (r := m'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w m'))
          (ordinaryOppositeNervePoint a) =
        iX.hom ≫ baseChangeMap (Over.w (relativeNerveToCoherentUnstraightening F₀))
          (ordinaryOppositeNervePoint a) := by
      apply pullback.hom_ext
      · exact (baseChangeMap_fst _ _).trans
          ((congrArg (pullback.fst _ _ ≫ ·) hm'hom).trans
            ((congrArg (· ≫ _) hfst.symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (iX.hom ≫ ·)
                  (baseChangeMap_fst (Over.w (relativeNerveToCoherentUnstraightening F₀))
                    (ordinaryOppositeNervePoint a)).symm).trans (Category.assoc _ _ _).symm))))
      · exact (baseChangeMap_snd _ _).trans
          (hsnd.symm.trans
            ((congrArg (iX.hom ≫ ·)
              (baseChangeMap_snd (Over.w (relativeNerveToCoherentUnstraightening F₀))
                (ordinaryOppositeNervePoint a)).symm).trans (Category.assoc _ _ _).symm))
    rw [hbc]
    let : (F₀.obj a).Quasicategory := hQ a
    let : ((F₀.obj a).op).Quasicategory := HigherToposTheory.quasicategory_op
    have hMate := isCategoricalEquivalence_projectionMate_of_quasicategory (F₀.obj a).op
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    apply SSet.categoricalEquivalences.comp_mem _ _
      (MorphismProperty.of_isIso SSet.categoricalEquivalences iX.hom)
    apply SSet.categoricalEquivalences.of_precomp (ordinaryOppositeRelativeNerveFiberIso F₀ a).hom _
      (MorphismProperty.of_isIso SSet.categoricalEquivalences _)
    apply SSet.categoricalEquivalences.of_postcomp _
      (ordinaryOppositeUnstraighteningFiberSingularIso F₀ a).hom
      (MorphismProperty.of_isIso SSet.categoricalEquivalences _)
    rw [actualFiberMap_comp_sourceIso_public F₀ a,
      relativeNerveCoherentFiberMap_eq_projectionMate F₀ a]
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hMate
  have hmEq : m = eX.hom ≫ m' ≫ eY.inv := by
    simp only [m', Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  change MarkedSSet.IsCartesianEquivalence m
  rw [hmEq]
  exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
    (MarkedSSet.isCartesianEquivalence_of_isIso eX.hom)
    ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hm'
      (MarkedSSet.isCartesianEquivalence_of_isIso eY.inv))

/-- **HTT Corollary 3.2.5.20** stated directly for a fibrant object `F` in the
projective model structure on `C ⥤ MarkedSSet.{u}` (as constructed in
`exists_markedProjectiveDiagramModel`). -/
theorem isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening_of_isFibrant
    [ModelCategory (C ⥤ MarkedSSet.{u})]
    (hF : fibrations (C ⥤ MarkedSSet.{u}) =
      (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp.functorCategory C)
    (F : C ⥤ MarkedSSet.{u}) [IsFibrant F] :
    MarkedSSet.IsCartesianEquivalence (markedRelativeNerveToCoherentUnstraightening F) := by
  obtain ⟨Mod, _, _, hAF, hAA, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  have hFib (c : C) :
      (F.obj c).obj.Quasicategory ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj,
          e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
    have h := (fibration_iff (terminal.from F)).1 (inferInstance : Fibration (terminal.from F))
    rw [hF] at h
    have hc := h c
    let : ModelCategory MarkedSSet.{u} := Mod
    have ht : IsTerminal (((evaluation C MarkedSSet.{u}).obj c).obj (⊤_ (C ⥤ MarkedSSet.{u}))) :=
      terminalIsTerminal.isTerminalObj ((evaluation C MarkedSSet.{u}).obj c) _
    have hfc : IsFibrant (F.obj c) :=
      (isFibrant_iff_of_isTerminal ((terminal.from F).app c) ht).2 ((fibration_iff _).2 (hAF ▸ hc))
    exact (hAA (F.obj c)).1 hfc
  exact isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening F
    (fun c ↦ (hFib c).1) (fun c ↦ (hFib c).2)

/-- Underlying total-space categorical equivalence for HTT Corollary 3.2.5.20:
when `F` is projectively fibrant, the underlying simplicial map
`(relativeNerve (F ⋙ forget)).op ⟶ (ordinaryOppositeUnstraightening (F ⋙ forget)).left`
is a categorical equivalence. -/
theorem isCategoricalEquivalence_markedRelativeNerveToCoherentUnstraightening
    (F : C ⥤ MarkedSSet.{u})
    (hQ : ∀ c, (F.obj c).obj.Quasicategory)
    (hM : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    SimplicialMap.IsCategoricalEquivalence
      (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left := by
  let X := (MarkedSSet.oppositeOver (nerve C)).obj (markedRelativeNerveFunctor.obj F)
  let Y := (coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C)).obj
    (ordinaryOppositeMarkedPresheaf F)
  let m : X ⟶ Y := markedRelativeNerveToCoherentUnstraightening F
  have hXrlp : MarkedSSet.markedAnodyne.rlp X.hom :=
    (MarkedSSet.markedAnodyne.rlp.cancel_right_of_respectsIso _
      (MarkedSSet.sharpOppositeIso (nerve C)).hom).2
      (rlp_op_markedRelativeNerveProjection F hQ hM)
  have hYrlp : MarkedSSet.markedAnodyne.rlp Y.hom :=
    rlp_markedAnodyne_coherentMarkedUnstraightening_ordinaryOpposite F hQ hM
  obtain ⟨hp, hXp⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hXrlp
  obtain ⟨hq, hYq⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hYrlp
  let X' := MarkedSSetOver.mk (MarkedSSet.natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hq) Y.hom.hom
  let eX : X ≅ X' := Over.isoMk (eqToIso hXp) (by
    apply MarkedSSet.hom_ext
    have hu : (eqToHom hXp).hom = 𝟙 X.left.obj := by
      change MarkedSSet.forget.map (eqToHom hXp) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hXp).hom ≫ X.hom.hom = X.hom.hom
    rw [hu, Category.id_comp])
  let eY : Y ≅ Y' := Over.isoMk (eqToIso hYq) (by
    apply MarkedSSet.hom_ext
    have hu : (eqToHom hYq).hom = 𝟙 Y.left.obj := by
      change MarkedSSet.forget.map (eqToHom hYq) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hYq).hom ≫ Y.hom.hom = Y.hom.hom
    rw [hu, Category.id_comp])
  have heX : eX.inv.left.hom = 𝟙 X.left.obj := by
    change MarkedSSet.forget.map (eqToHom hXp.symm) = _
    rw [eqToHom_map]
    rfl
  have heY : eY.hom.left.hom = 𝟙 Y.left.obj := by
    change MarkedSSet.forget.map (eqToHom hYq) = _
    rw [eqToHom_map]
    rfl
  have hm := isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening F hQ hM
  have hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ X.left.obj,
      IsCartesianEdge X.hom.hom e → IsCartesianEdge Y.hom.hom (e ≫ m.left.hom) := by
    intro e he
    have heX' : e ≫ eX.inv.left.hom ∈ X.left.marked := eX.inv.left.map_mem he
    have heX'' : e ∈ X.left.marked := by
      simpa only [heX, Category.comp_id] using heX'
    have heY' : (e ≫ m.left.hom) ≫ eY.hom.left.hom ∈ Y'.left.marked :=
      eY.hom.left.map_mem (m.left.map_mem heX'')
    change IsCartesianEdge Y.hom.hom ((e ≫ m.left.hom) ≫ eY.hom.left.hom) at heY'
    simpa only [heY, Category.comp_id] using heY'
  have hmEq : (MarkedSSet.naturalOverHomEquiv hp hq).symm
      ⟨Over.homMk m.left.hom (congrArg MarkedSSet.Hom.hom (Over.w m)), hf⟩ =
      eX.inv ≫ m ≫ eY.hom := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    change m.left.hom = eX.inv.left.hom ≫ m.left.hom ≫ eY.hom.left.hom
    erw [heX, heY, Category.id_comp, Category.comp_id]
  have hCart : MarkedSSet.IsCartesianEquivalence
      ((MarkedSSet.naturalOverHomEquiv hp hq).symm
        ⟨Over.homMk m.left.hom (congrArg MarkedSSet.Hom.hom (Over.w m)), hf⟩) := by
    rw [hmEq]
    exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eX.inv)
      ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hm
        (MarkedSSet.isCartesianEquivalence_of_isIso eY.hom))
  exact ((cartesianFibrationEquivalence_tfae hp hq m.left.hom
    (congrArg MarkedSSet.Hom.hom (Over.w m)) hf).out 3 1).1 hCart

end Corollary32520

end

end HigherToposTheory.RelativeNerve

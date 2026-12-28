module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalInitialArrows
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalInitialArrows
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# The actual marked arrow and the fixed-space section

The source of the same canonical coefficient arrow matches the evaluation
of an inverse-image coefficient from spaces. Lifting this comparison in
the marked right fibration gives the pair over the fixed-space section
on the original strict slice base.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.LeftExactInfinityCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

private theorem opEdgeMap_source_app {W : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ W) :
    (opEdgeMap f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  let a := (stdSimplex.opIso (⦋0⦌ : SimplexCategory)).inv
  have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
      (stdSimplex.opIso ⦋1⦌).inv =
      a ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply (SSet.opObjEquiv (X := (Δ[1] : SSet.{v}))).injective
    apply stdSimplex.objEquiv.injective
    ext t
    fin_cases t
    rfl
  have hPt : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫ opEdgeMap f =
      SSet.const (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    unfold opEdgeMap
    rw [← Category.assoc, hδ, Category.assoc, ← Functor.map_comp, stdSimplex.δ_zero_eq_const,
      SSet.const_comp, opFunctor_map_const_vertex]
    exact Iso.inv_hom_id_assoc (stdSimplex.opIso ⦋0⦌) _
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at hPt
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hPt

private def actualSliceCanonicalCoefficientChart
    (K : spaces.{u} _⦋0⦌) {W : SSet.{u + 2}} :
    let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
    let P := fixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    (U.obj P ⟶ W) → (U.obj (spaceSliceTopos K).op ⟶ W.op) := by
  intro d P U J
  let q := overcategoryToFixedTargetArrowFiber d
  exact U.map (SSet.opFunctor.map q) ≫ (uliftOpIsoLocal P).inv ≫ SSet.opFunctor.map J

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceCanonicalCoefficientChart_source
    (K : spaces.{u} _⦋0⦌) {W : SSet.{u + 2}} :
    let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
    let P := fixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let q := overcategoryToFixedTargetArrowFiber d
    let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    ∀ J : U.obj P ⟶ W,
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ J
      let β := opEdgeMap (r ≫ α)
      let η := spaceSliceInverseImageOp K ≫ actualSliceCanonicalCoefficientChart K J
      spaceOpPoint K ≫ η = stdSimplex.δ (1 : Fin 2) ≫ β := by
  intro d P U q r J α β η
  let x := (spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) K
  let e := (actualSliceCanonicalUnitEdge K).map q
  let p := SSet.yonedaEquiv.symm e.edge
  have hT : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = q.app (op ⦋0⦌) x := by
    have hδ := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at hδ
    simpa only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hδ
  have hα : (r ≫ α).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      J.app (op ⦋0⦌) (ULift.up (q.app (op ⦋0⦌) x)) := by
    change J.app (op ⦋0⦌) (ULift.up (p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = _
    rw [hT]
  have hβ : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.opObjEquiv.symm (J.app (op ⦋0⦌) (ULift.up (q.app (op ⦋0⦌) x))) :=
    (opEdgeMap_source_app (r ≫ α)).trans (congrArg SSet.opObjEquiv.symm hα)
  calc
    spaceOpPoint K ≫ η =
        SSet.const (SSet.opObjEquiv.symm (J.app (op ⦋0⦌) (ULift.up (q.app (op ⦋0⦌) x)))) := by
      change SSet.const (ULift.up (SSet.opObjEquiv.symm K)) ≫ η = _
      rw [SSet.const_comp]
      rfl
    _ = SSet.const (β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := congrArg SSet.const hβ.symm
    _ = stdSimplex.δ (1 : Fin 2) ≫ β := by rw [stdSimplex.δ_one_eq_const, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sourcePointMatch_of_markedArrowComparison
    {C D W V : SSet.{v}} [C.Quasicategory] [D.Quasicategory] [W.Quasicategory] [V.Quasicategory]
    (a : (Δ[1] : SSet.{v}) ⟶ D) (β : (Δ[1] : SSet.{v}) ⟶ W) (G : D ⟶ V) (J : W ⟶ V)
    (hG : categoricalEquivalences G) (hJ : categoricalEquivalences J)
    (h : AreHomotopic (a ≫ G) (β ≫ J))
    (η : C ⟶ W) (k : (Δ[0] : SSet.{v}) ⟶ C)
    (hη : k ≫ η = stdSimplex.δ (1 : Fin 2) ≫ β) :
    ∃ η' : C ⟶ D, AreEquivalentFunctors η' η ∧
      AreHomotopic (k ≫ η') (stdSimplex.δ (1 : Fin 2) ≫ a) := by
  obtain ⟨I, hGI, hIG⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hG
  have hI : categoricalEquivalences I := (categoricalEquivalences_iff_exists_inverse _).2 ⟨G, hIG, hGI⟩
  have hD : AreHomotopic (G ≫ I) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hGI
  have hV : AreHomotopic (I ≫ G) (𝟙 V) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hIG
  let η' := η ≫ J ≫ I
  refine ⟨η', ?_, ?_⟩
  · have h₀ : AreEquivalentFunctors η' (η ≫ J) := by
      refine ⟨𝟙 C, G, categoricalEquivalences.id_mem _, hG, ?_⟩
      simpa only [η', Category.assoc, Category.comp_id, Category.id_comp] using hV.comp_left (η ≫ J)
    have h₁ : AreEquivalentFunctors η (η ≫ J) :=
      ⟨𝟙 C, J, categoricalEquivalences.id_mem _, hJ, by rw [Category.id_comp]; exact .refl _⟩
    exact h₀.trans h₁.symm
  · let δ : (Δ[0] : SSet.{v}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
    have h₀ := (h.symm.comp_left δ).comp_right I
    have h₁ := hD.comp_left (δ ≫ a)
    simp only [Category.assoc, Category.comp_id] at h₀ h₁
    have hEq : k ≫ η' = δ ≫ β ≫ J ≫ I := by
      simp only [η', ← Category.assoc, hη, δ]
    rw [hEq]
    exact h₀.trans h₁

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_inverseImage_actualMarkedCanonicalSource
    (K : spaces.{u} _⦋0⦌) {D : SmallQuasicategory.{u + 1}}
    {W V : SSet.{u + 2}} [W.Quasicategory] [V.Quasicategory] :
    let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
    let P := fixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let q := overcategoryToFixedTargetArrowFiber d
    let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    ∀ (d₀ : U.obj P ⟶ W) (e : U.obj (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.lift D)
      (G : U.obj D.1.op ⟶ V) (J : W.op ⟶ V),
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
      let a := opEdgeMap (r ≫ e) ≫ (HigherToposTheory.ToposShape.uliftOpIso D.1).inv
      categoricalEquivalences d₀ → categoricalEquivalences G → categoricalEquivalences J →
      AreHomotopic (SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso D.1).inv ≫ G)
        (SSet.opFunctor.map α ≫ J) →
      ∃ η : U.obj spaces.{u}.op ⟶ U.obj D.1.op,
        PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map η) ∧
        IsLeftExact (SSet.opFunctor.map η) ∧
        AreHomotopic (spaceOpPoint K ≫ η) (stdSimplex.δ (1 : Fin 2) ≫ a) := by
  intro d P U q r d₀ e G J α a hd₀ hG hJ h
  let C := actualSliceCanonicalCoefficientChart K d₀
  let η := spaceSliceInverseImageOp K ≫ C
  let β := opEdgeMap (r ≫ α)
  let n := (stdSimplex.opIso (⦋1⦌ : SimplexCategory)).inv ≫ SSet.opFunctor.map r
  let : (spaceSliceTopos K).Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  let : P.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  let : D.1.Quasicategory := D.2
  let : (catInfinity.lift D).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  let : (catInfinity.lift D).op.Quasicategory := quasicategory_op
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  have quasicatOpLift (A : SSet.{u + 1}) [A.Quasicategory] : (U.obj A.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  let : (U.obj spaces.{u}.op).Quasicategory := quasicatOpLift _
  let : (U.obj D.1.op).Quasicategory := quasicatOpLift _
  let : (U.obj (spaceSliceTopos K).op).Quasicategory := quasicatOpLift _
  let : (U.obj spaces.{u}.op).op.Quasicategory := quasicategory_op
  let : (U.obj D.1.op).op.Quasicategory := quasicategory_op
  let : (U.obj (spaceSliceTopos K).op).op.Quasicategory := quasicategory_op
  let : W.op.Quasicategory := quasicategory_op
  let : W.op.op.Quasicategory := quasicategory_op
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj P).op.Quasicategory := quasicategory_op
  have hq : categoricalEquivalences q := categoricalEquivalences_overcategoryToFixedTargetArrowFiber d
  have hC : categoricalEquivalences C := by
    change categoricalEquivalences
      (U.map (SSet.opFunctor.map q) ≫ (uliftOpIsoLocal P).inv ≫ SSet.opFunctor.map d₀)
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map ((categoricalEquivalences_op_iff q).2 hq))
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        ((categoricalEquivalences_op_iff _).2 hd₀))
  have hβ : spaceOpPoint K ≫ η = stdSimplex.δ (1 : Fin 2) ≫ β :=
    actualSliceCanonicalCoefficientChart_source K d₀
  have h' : AreHomotopic (a ≫ G) (β ≫ J) := by
    have ha : a = n ≫ SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso D.1).inv := by
      simp only [a, n, opEdgeMap, Functor.map_comp, Category.assoc]
    have hβ' : β = n ≫ SSet.opFunctor.map α := by
      simp only [β, n, opEdgeMap, Functor.map_comp, Category.assoc]
    rw [ha, hβ']
    simpa only [Category.assoc] using h.comp_left n
  obtain ⟨η', hEq, hSource⟩ :=
    exists_sourcePointMatch_of_markedArrowComparison (D := U.obj D.1.op)
      a β G J hG hJ h' η (spaceOpPoint K) hβ
  have hCOp := (categoricalEquivalences_op_iff C).2 hC
  have hη : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map η) ∧
      IsLeftExact (SSet.opFunctor.map η) := by
    have H := isInverseImage_spaceSliceInverseImageOp K
    change PresheafAmbient.PreservesSmallColimits.{u}
        (SSet.opFunctor.map (spaceSliceInverseImageOp K ≫ C)) ∧
      IsLeftExact (SSet.opFunctor.map (spaceSliceInverseImageOp K ≫ C))
    rw [Functor.map_comp]
    exact ⟨preservesSmallColimits_comp H.1 (preservesSmallColimits_of_categoricalEquivalences hCOp),
      isLeftExact_comp H.2 (isLeftExact_of_categoricalEquivalences hCOp)⟩
  exact ⟨η', hEq.op.preservesSmallColimits_iff.2 hη.1, hEq.op.isLeftExact_iff.2 hη.2, hSource⟩

set_option backward.isDefEq.respectTransparency false in
private theorem lTopCoeffRestrictionAlong_comp_inclusion
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (η : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (hη : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map η) ∧
      IsLeftExact (SSet.opFunctor.map η)) :
    lTopCoeffRestrictionAlong X hX η hη ≫ lTopInverseImageCoefficientInclusion spaces.{u} =
      lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre η lTopMarkedFibration.{u} := by
  apply Over.OverMorphism.ext
  change (lTopCoeffRestrictionAlong X hX η hη).left ≫ (lTopInverseImageCoeffSub spaces.{u}).ι =
    (lTopInverseImageCoeffSub X).ι ≫ (coefficientProjectionPre η lTopMarkedFibration.{u}).left
  simp only [lTopCoeffRestrictionAlong, Over.homMk_left, Subcomplex.lift_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_of_codomain_rlp_monomorphisms
    {B : SSet.{v}} {P Q : Over B} (hq : (monomorphisms SSet.{v}).rlp Q.hom)
    (f g : P ⟶ Q) : SimplicialHomotopicOver f g := by
  let I := (Δ[1] : SSet.{v})
  let l : P.left ⨿ P.left ⟶ P.left ⊗ I := coprod.desc (SSet.ι₀ : P.left ⟶ P.left ⊗ I) SSet.ι₁
  have hm : Mono l := mono_coprod_desc_const_endpoints P.left I (by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h))
  let K := coprod.desc f.left g.left
  let p : P.left ⊗ I ⟶ B := fst _ _ ≫ P.hom
  let sq : CommSq K l Q.hom p := ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Over.w f]
      simp only [p, l, I, coprod.inl_desc_assoc, SSet.ι₀_fst_assoc]
    · rw [coprod.inr_desc_assoc, Over.w g]
      simp only [p, l, I, coprod.inr_desc_assoc, SSet.ι₁_fst_assoc]⟩
  have : HasLiftingProperty l Q.hom := hq _ hm
  refine ⟨simplicialHomotopyOfCylinder sq.lift ?_ ?_, sq.fac_right⟩
  · have h := congrArg (coprod.inl ≫ ·) sq.fac_left
    simpa only [K, l, ← Category.assoc, coprod.inl_desc] using h
  · have h := congrArg (coprod.inr ≫ ·) sq.fac_left
    simpa only [K, l, ← Category.assoc, coprod.inr_desc] using h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_lift_homotopy_of_rightFibration
    {B : SSet.{v}} {P Q R : Over B} (g : Q ⟶ R) (hg : rightFibrations g.left)
    (f : P ⟶ Q) (t : P ⟶ R) (h : SimplicialHomotopicOver t (f ≫ g)) :
    ∃ f' : P ⟶ Q, f' ≫ g = t ∧ SimplicialHomotopicOver f' f := by
  obtain ⟨H, hH⟩ := h
  let sq : CommSq f.left (SSet.ι₁ (X := P.left)) g.left H.h := ⟨H.h₁.symm⟩
  have : HasLiftingProperty (SSet.ι₁ (X := P.left)) g.left :=
    rightAnodyneExtensions_terminalCylinderEndpoint P.left _ hg
  have hOver : sq.lift ≫ Q.hom = fst P.left Δ[1] ≫ P.hom := by
    rw [← g.w, ← Category.assoc, sq.fac_right, hH]
  let f' : P ⟶ Q := Over.homMk (SSet.ι₀ ≫ sq.lift) (by rw [Category.assoc, hOver, SSet.ι₀_fst_assoc])
  refine ⟨f', ?_, simplicialHomotopyOfCylinder sq.lift rfl sq.fac_left, hOver⟩
  apply Over.OverMorphism.ext
  change (SSet.ι₀ ≫ sq.lift) ≫ g.left = t.left
  rw [Category.assoc, sq.fac_right, H.h₀]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_canonicalSectionPair_of_initialArrowComparison
    {R : Over (LTop.{u} : SSet.{u + 2}).op} (x : (Δ[0] : SSet.{u + 2}) ⟶ R.left)
    (hx : rightAnodyneExtensions x) (K : spaces.{u} _⦋0⦌)
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (η : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (hη : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map η) ∧
      IsLeftExact (SSet.opFunctor.map η))
    (hSource : AreHomotopic (spaceOpPoint K ≫ η) (stdSimplex.δ (1 : Fin 2) ≫ a))
    (s : R ⟶ Over.mk (lTopInverseImageCoeffProj X)) (m : R ⟶ Over.mk lTopArrowInitialProj.{u})
    (hm : m ≫ lTopInitialArrowCoefficientInclusion =
      s ≫ lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre a lTopMarkedFibration.{u}) :
    let p := lTopArrowInitialEvalZero.{u}.left
    let c := (lTopSpaceCoeffPointSection K).left
    ∃ (m₁ m₂ : R ⟶ Over.mk lTopArrowInitialProj.{u})
      (n : R ⟶ Over.mk (pullback.snd p c)),
      SimplicialHomotopicOver m₂ m₁ ∧ SimplicialHomotopicOver m₁ m ∧
      n.left ≫ pullback.fst p c = m₂.left := by
  intro p c
  let S := (LTop.{u} : SSet.{u + 2}).op
  let Z := lTopMarkedFibration.{u}
  let g := s ≫ lTopInverseImageCoefficientInclusion X
  let t := s ≫ lTopCoeffRestrictionAlong X hX η hη
  let f := lTopArrowInitialEvalZero.{u}
  let k := spaceOpPoint K
  let e₁ := k ≫ η
  let e₂ := stdSimplex.δ (1 : Fin 2) ≫ a
  let z := lTopSpacesEvalAt K
  have htz : t ≫ z = g ≫ coefficientProjectionPre e₁ Z := by
    have hz : z = lTopInverseImageCoefficientInclusion spaces.{u} ≫ coefficientProjectionPre k Z := rfl
    change (s ≫ lTopCoeffRestrictionAlong X hX η hη) ≫ z = _
    rw [hz, Category.assoc, ← Category.assoc (lTopCoeffRestrictionAlong X hX η hη),
      lTopCoeffRestrictionAlong_comp_inclusion]
    simp only [g, e₁, Z, coefficientProjectionPre_comp, Category.assoc]
  have hmf : m ≫ f = g ≫ coefficientProjectionPre e₂ Z := by
    have hf : f = lTopInitialArrowCoefficientInclusion ≫ coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z := rfl
    rw [hf, ← Category.assoc, hm]
    simp only [g, e₂, Z, coefficientProjectionPre_comp, Category.assoc]
  have hCh : SimplicialHomotopicOver (t ≫ z) (m ≫ f) := by
    rw [htz, hmf]
    apply homotopicOver_coefficientProjectionPre_of_homotopicAtPoint rlp_lTopMarkedFibration.{u}
      x hx g (g ≫ coefficientProjectionPre e₂ Z) e₁
    rw [coefficientSectionPointFunctor_pre]
    exact hSource.comp_right _
  obtain ⟨m₁, hm₁, H₁⟩ := exists_lift_homotopy_of_rightFibration f
    rightFibrations_lTopArrowInitialEvalZero.{u} m (t ≫ z) hCh
  let b₀ : R ⟶ Over.mk (𝟙 S) := Over.homMk R.hom (Category.comp_id _)
  let t₀ := b₀ ≫ lTopSpacesCoeffSection.{u}
  have hF : (monomorphisms SSet.{u + 2}).rlp (lTopInverseImageCoeffProj spaces.{u}) :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u}
  have hSpaces : SimplicialHomotopicOver (t₀ ≫ z) (m₁ ≫ f) := by
    rw [hm₁]
    exact homotopicOver_postcompose (homotopicOver_of_codomain_rlp_monomorphisms hF t₀ t) z
  obtain ⟨m₂, hm₂, H₂⟩ := exists_lift_homotopy_of_rightFibration f
    rightFibrations_lTopArrowInitialEvalZero.{u} m₁ (t₀ ≫ z) hSpaces
  have hPair : m₂.left ≫ p = R.hom ≫ c := by
    have hEq := congrArg Over.Hom.left hm₂
    change m₂.left ≫ p = (R.hom ≫ lTopSpacesCoeffSection.{u}.left) ≫ z.left at hEq
    exact hEq.trans (Category.assoc _ _ _)
  let n : R ⟶ Over.mk (pullback.snd p c) :=
    Over.homMk (pullback.lift m₂.left R.hom hPair) (pullback.lift_snd _ _ _)
  exact ⟨m₁, m₂, n, H₂, H₁, pullback.lift_fst _ _ _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_homEquiv_of_homotopicOver
    {B S : SSet.{v}} (b : B ⟶ S) {P : Over B} {Q : Over S}
    {f g : (Over.map b).obj P ⟶ Q} (h : SimplicialHomotopicOver f g) :
    SimplicialHomotopicOver ((Over.mapPullbackAdj b).homEquiv P Q f)
      ((Over.mapPullbackAdj b).homEquiv P Q g) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact (h.baseChange b).precomp ((Over.mapPullbackAdj b).unit.app P)

set_option backward.isDefEq.respectTransparency false in
/-- The marked arrow projection of the canonical fixed-space section pair. -/
def lTopCanonicalSectionPairArrow (K : spaces.{u} _⦋0⦌) :
    Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left) ⟶
      Over.mk lTopArrowInitialProj.{u} := by
  let p := lTopArrowInitialEvalZero.{u}.left
  let c := (lTopSpaceCoeffPointSection K).left
  let q := MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}
  refine Over.homMk (pullback.fst p c) ?_
  change pullback.fst p c ≫ lTopArrowInitialProj.{u} = pullback.snd p c
  have hp : p ≫ q = lTopArrowInitialProj.{u} := Over.w lTopArrowInitialEvalZero.{u}
  have hc : c ≫ q = 𝟙 _ := Over.w (lTopSpaceCoeffPointSection K)
  rw [← hp, pullback.condition_assoc, hc, Category.comp_id]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_canonicalSectionPair_over_spaceBase
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    {R : Over B} (x : (Δ[0] : SSet.{u + 2}) ⟶ R.left) (hx : rightAnodyneExtensions x)
    (K : spaces.{u} _⦋0⦌) (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (η : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (hη : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map η) ∧
      IsLeftExact (SSet.opFunctor.map η))
    (hSource : AreHomotopic (spaceOpPoint K ≫ η) (stdSimplex.δ (1 : Fin 2) ≫ a))
    (s : R ⟶ (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X)))
    (m : R ⟶ (Over.pullback b).obj (Over.mk lTopArrowInitialProj.{u}))
    (hm : m ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
      s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X) ≫
        (Over.pullback b).map (coefficientProjectionPre a lTopMarkedFibration.{u})) :
    let p := lTopArrowInitialEvalZero.{u}.left
    let c := (lTopSpaceCoeffPointSection K).left
    ∃ (m₁ m₂ : R ⟶ (Over.pullback b).obj (Over.mk lTopArrowInitialProj.{u}))
      (n : R ⟶ (Over.pullback b).obj (Over.mk (pullback.snd p c))),
      SimplicialHomotopicOver m₂ m₁ ∧ SimplicialHomotopicOver m₁ m ∧
      n ≫ (Over.pullback b).map (lTopCanonicalSectionPairArrow K) = m₂ := by
  intro p c
  let U := Over.pullback b
  let adj := Over.mapPullbackAdj b
  let M := (Over.map b).obj R
  let Z := lTopMarkedFibration.{u}
  let ι := lTopInitialArrowCoefficientInclusion.{u}
  let j := lTopInverseImageCoefficientInclusion X
  let f := coefficientProjectionPre a Z
  let g := (adj.homEquiv R _).symm s
  let m₀ := (adj.homEquiv R _).symm m
  have h : m₀ ≫ ι = g ≫ j ≫ f := by
    have H := congrArg ((adj.homEquiv R (Over.mk (MarkedSSet.coefficientProjection Δ[1] Z))).symm) hm
    change (adj.homEquiv R _).symm (m ≫ U.map ι) =
      (adj.homEquiv R _).symm (s ≫ U.map j ≫ U.map f) at H
    rw [← Functor.map_comp, adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm] at H
    exact H
  obtain ⟨a₁, a₂, t, H₂, H₁, ht⟩ :=
    exists_canonicalSectionPair_of_initialArrowComparison (R := M) x hx K X hX a η hη hSource g m₀ h
  let m₁ := adj.homEquiv R _ a₁
  let m₂ := adj.homEquiv R _ a₂
  let n := adj.homEquiv R _ t
  have h₀ : adj.homEquiv R _ m₀ = m := Equiv.apply_symm_apply _ _
  have h₁ : SimplicialHomotopicOver m₁ m :=
    h₀ ▸ homotopicOver_homEquiv_of_homotopicOver b H₁
  refine ⟨m₁, m₂, n, homotopicOver_homEquiv_of_homotopicOver b H₂, h₁, ?_⟩
  have hEq : t ≫ lTopCanonicalSectionPairArrow K = a₂ := Over.OverMorphism.ext ht
  change adj.homEquiv R _ t ≫ U.map (lTopCanonicalSectionPairArrow K) = adj.homEquiv R _ a₂
  rw [← adj.homEquiv_naturality_right, hEq]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rightAnodyneExtensions_actualSliceStrictIdentity
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let i := pullback.fst (arrowEndpoint C 1) d
    let a := arrowEndpoint C 0
    let P := Over.mk (U.map (i ≫ a))
    let k : B _⦋0⦌ := ULift.up K
    let q := actualSliceStrictSourceComparison K
    let z := q.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    rightAnodyneExtensions (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ P.left) := by
  intro C B U d i a P k q z
  let A := (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let v := overcategoryVertex (Edge.id k)
  have hs : rightFibrations P.hom := rightFibrations_ulift (rightFibrations_actualStrictSource d)
  have hp := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection A)
  let : (simplicialOvercategory A).Quasicategory := quasicategory_simplicialOvercategory A
  let : InnerFibration P.hom := ⟨rightFibrations_le_innerFibrations _ hs⟩
  let : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  have hqe := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence q hp hs).1
    (rightFibrationPointwiseEquivalence_actualSliceStrictSourceComparison K)
  have hz : IsFinal P.left z := (SimplicialMap.isHFinal_iff_isFinal z).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hqe v).2
      ((SimplicialMap.isHFinal_iff_isFinal v).2 (isFinal_overcategoryVertex_id k)))
  exact hz.rightAnodyneExtensions_point

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over the original literal strict slice, the actual marked arrow compares
with a pair over the canonical fixed-space section. The pair projects to the
last lift, with both homotopies over the original space base. -/
theorem exists_actualSliceLiteralCanonicalSectionPair
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i := pullback.fst (arrowEndpoint C 1) d
    let a₀ := arrowEndpoint C 0
    let q := overcategoryToFixedTargetArrowFiber d
    let R := Over.mk (U.map (i ≫ a₀))
    let k : B _⦋0⦌ := ULift.up K
    let k₀ : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let b := actualSliceOppositeBase ψ
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k₀ ≫ b)))
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Z₀ := cartesianClassifierPullback (actualSliceRawClassifierDiagram ψ)
    let W := pullback Z₀.hom.hom k₀
    let Z := lTopMarkedFibration.{u}
    let p := MarkedSSet.coefficientProjection (U.obj X.op) Z
    let j := lTopInverseImageCoefficientInclusion X
    let QL := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let qa := (Over.pullback b).obj (Over.mk lTopArrowInitialProj.{u})
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    ∀ (m : R ⟶ Q) (s : Q ⟶ QL) (d₀ : U.obj P ⟶ W)
      (e : U.obj (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.lift D),
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
      let v := ((s ≫ (Over.pullback b).map j).left ≫ pullback.fst p b).app (op ⦋0⦌) u
      let G := coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v
      let V := pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) v))
      let a := opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ e) ≫ (uliftOpIso X).inv
      categoricalEquivalences d₀ → categoricalEquivalences G →
      ∀ J : W.op ⟶ V, categoricalEquivalences J →
        AreHomotopic (SSet.opFunctor.map e ≫ (uliftOpIso X).inv ≫ G) (SSet.opFunctor.map α ≫ J) →
      let p₀ := lTopArrowInitialEvalZero.{u}.left
      let c := (lTopSpaceCoeffPointSection K).left
      ∃ (r : Q ⟶ qa) (r₁ r₂ : R ⟶ qa)
        (n : R ⟶ (Over.pullback b).obj (Over.mk (pullback.snd p₀ c))),
        r ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
          s ≫ (Over.pullback b).map j ≫ (Over.pullback b).map (coefficientProjectionPre a Z) ∧
        SimplicialHomotopicOver r₂ r₁ ∧ SimplicialHomotopicOver r₁ (m ≫ r) ∧
        n ≫ (Over.pullback b).map (lTopCanonicalSectionPairArrow K) = r₂ := by
  intro C B U d P i a₀ q R k k₀ b Q D X Z₀ W Z p j QL qa u m s d₀ e α v G V a hd₀ hG J hJ h p₀ c
  let hZ := cartesianClassifierPullback_rlp (actualSliceRawClassifierDiagram ψ)
  let : InnerFibration Z₀.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z₀.hom.hom k₀)
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have hα : IsFinal W (α.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))) :=
    isFinal_source_of_charted_actualSliceCanonicalUnit hZ K k₀ d₀ hd₀
  obtain ⟨r, hr⟩ := exists_actualSliceWholeMarkedInitialArrow ψ K e α hα s hG J hJ h
  obtain ⟨η, hCol, hLex, hSource⟩ :=
    exists_inverseImage_actualMarkedCanonicalSource (D := D) K d₀ e G J hd₀ hG hJ h
  let z := (actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
  let x : (Δ[0] : SSet.{u + 2}) ⟶ R.left := SSet.const z
  have hx : rightAnodyneExtensions x := rightAnodyneExtensions_actualSliceStrictIdentity K
  have hXR := isInfinityTopos_actualSliceRawClassifierCoefficient ψ K
  have hr' : (m ≫ r) ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
      (m ≫ s) ≫ (Over.pullback b).map j ≫ (Over.pullback b).map (coefficientProjectionPre a Z) := by
    simpa only [Category.assoc] using congrArg (m ≫ ·) hr
  obtain ⟨r₁, r₂, n, H₂, H₁, hn⟩ :=
    exists_canonicalSectionPair_over_spaceBase b x hx K X hXR a η ⟨hCol, hLex⟩ hSource
      (m ≫ s) (m ≫ r) hr'
  exact ⟨r, r₁, r₂, n, hr, H₂, H₁, hn⟩

end
end HigherToposTheory.ToposShape

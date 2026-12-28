module

import HigherToposTheory.Chapter7.VerdierMarkedComparison
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import all HigherToposTheory.Chapter7.VerdierBasepoint
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all Examples.VerdierBasepoint
import Examples.HypercoverFiniteRefinement
import all Examples.HypercoverLocalHornRefinement
import all Examples.VerdierLocalHornRefinement
import all Examples.LocalHornLifting
import all HigherToposTheory.Chapter7.VerdierSphereCoordinates
import all HigherToposTheory.Chapter7.VerdierMarkedTarget
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! The local comparison in both degrees at an original moving global point. -/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace HigherToposTheory.VerdierMarkedComparisonExample

open HypercoverIndex HypercoverFiniteRefinement LocalModelStructure VerdierClasses
open VerdierBasepointExample

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev J₀ : GrothendieckTopology Site := ⊥

private theorem coefficient_fibrant (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
    (hc : letI := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet) :
    letI := M; IsFibrant G := by
  let := M
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro A B i hi
  have hi' := hi.1
  rw [hc, injectiveCofibrations_iff] at hi'
  have hm : Mono (i.app (op base)) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).1 (hi' (op base))
  constructor
  intro g b _
  have sq : CommSq (g.app (op base)) (i.app (op base)) (terminal.from Y) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let := rlp_terminal_from_nerveCodiscrete Bool (i.app (op base)) hm
  let τ (T : Siteᵒᵖ) : T ⟶ op base := (Codiscrete.iso base T.unop).hom.op
  let l : B ⟶ G :=
    { app := fun T => B.map (τ T) ≫ sq.lift
      naturality := by
        intro T U e
        change B.map e ≫ B.map (τ U) ≫ sq.lift = (B.map (τ T) ≫ sq.lift) ≫ 𝟙 _
        rw [← Category.assoc, ← Functor.map_comp, Category.comp_id,
          Subsingleton.elim (e ≫ τ U) (τ T)] }
  refine CommSq.HasLift.mk' ⟨l, ?_, terminal.hom_ext _ _⟩
  apply NatTrans.ext
  funext T
  change i.app T ≫ B.map (τ T) ≫ sq.lift = g.app T
  rw [← Category.assoc, ← i.naturality (τ T), Category.assoc, sq.fac_left]
  exact (Category.comp_id _).symm.trans (g.naturality (τ T))

/-- The identity hypercover represents the true global point by the false
point and the actual intervening edge. Both degree comparisons apply, and
the original constant zero-sphere maps to the component of the true vertex. -/
theorem moving_markedLocalComparison (n : ℕ) :
    ∃ (V : Index (ObjectClass.split J₀ base)) (v : V.obj.left ⟶ G) (p : BaseMap base G _⦋0⦌)
      (a : Marked V) (_ : RepresentsBasepoint v (𝟙 G) p)
      (_ : ColimitCocone (markedSource V (n + 1) v))
      (T : ColimitCocone (markedSource V 0 v)) (hp : T.cocone.pt = π₀ (BaseMap base G)),
      simplicialPresheafMappingVertexEquiv V.obj.left G (v ≫ 𝟙 G) ≠ pointRestriction V p ∧
      Eq.mp hp (T.cocone.ι.app (op a) (Quot.mk _ (constantSphere 0 (mark a).hom.left v))) =
        π₀.mk p := by
  obtain ⟨M, hc, hw, _⟩ := exists_localModelStructure J₀
  let V : Index (ObjectClass.split J₀ base) := ofAugmentation _ (𝟙 _)
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J₀)
  let v := label V.obj.left false
  let p : BaseMap base G _⦋0⦌ := simplicialPresheafMappingVertexEquiv _ _
    (label (representableSSet base) true)
  let a := marked (𝟙 V) StrictLocalLifting.StrictLocalAcyclic.id
  let e := (simplicialPresheafMappingHomEquiv V.obj.left G Δ[1]).symm (prism V.obj.left)
  let d := pointPathOfPrism (prism V.obj.left)
  have h₀ : pathEnd d 0 = simplicialPresheafMappingVertexEquiv V.obj.left G (v ≫ 𝟙 G) := by
    rw [pathEnd_pointPathOfPrism, prism_face, Category.comp_id, simplicialPresheafMappingVertexEquiv_apply]
    rfl
  have h₁ : pathEnd d 1 = pointRestriction V p := by
    change pathEnd (pointPathOfPrism (prism V.obj.left)) 1 =
      (simplicialPresheafMappingPrecomp G (𝟙 (representableSSet base))).app (op ⦋0⦌) p
    rw [pathEnd_pointPathOfPrism, prism_face, simplicialPresheafMappingPrecomp_id,
      NatTrans.id_app, types_id_apply]
    rw [show p = simplicialPresheafMappingVertexEquiv _ _ (label (representableSSet base) true) from rfl,
      simplicialPresheafMappingVertexEquiv_apply]
    rfl
  let path : RepresentsBasepoint v (𝟙 G) p := Edge.mk (SSet.yonedaEquiv e) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp]
    exact (pathEnd_pointPathVertex e 0).symm.trans h₀) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp]
    exact (pathEnd_pointPathVertex e 1).symm.trans h₁)
  have hη : IsLocalEquivalence J₀ (𝟙 G) := by
    let := M
    change localEquivalences J₀ (𝟙 G)
    rw [← hw]
    exact MorphismProperty.id_mem _ _
  have hkan : ∀ T, (G.obj T).KanComplex := by
    intro T
    refine (isFibrant_iff _).2 ⟨?_⟩
    rw [modelCategoryQuillen.fibrations_eq]
    exact MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _
      (rlp_terminal_from_nerveCodiscrete Bool)
  let hG := coefficient_fibrant M hc
  let T := zeroMarkedLocalComparison M hc hw (𝟙 G) v hG hη hkan
  let T' := pointedMarkedLocalComparison M hc hw (𝟙 G) v hG n p d h₀ h₁ hη hkan
  refine ⟨V, v, p, a, path, T', T, rfl, ?_,
    zeroMarkedLocalComparison_constant M hc hw (𝟙 G) v hG hη hkan a path⟩
  intro he
  have he' := congrArg (fun φ : simplicialPresheafMappingSpace V.obj.left G _⦋0⦌ =>
    (((φ.app (op base)).app (op ⦋0⦌) (PUnit.unit, stdSimplex.obj₀Equiv.symm 0)).obj 0).as) he
  exact Bool.false_ne_true he'



end

end HigherToposTheory.VerdierMarkedComparisonExample

namespace HigherToposTheory.LocalHornLiftingExample

open HypercoverIndex HypercoverFiniteRefinement LocalModelStructure StrictLocalLifting VerdierClasses
open VerdierRelativeLifting.MovingExample (point interval firstVertex forward)

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : EnrichedOrdinaryCategory SSet (Siteᵒᵖ ⥤ SSet) := diagramSimplicialEnrichment Siteᵒᵖ

/-- The original coefficient has a non-Kan section. Its two zero-spheres
have distinct images in an actual fibrant replacement, where equality of
their classes gives a cylinder on the original mark and equality after
an actual strict refinement. -/
theorem moving_marked_injectivity :
    LocalHornLifts topology (terminal.from LTarget) ∧
    ¬ (LTarget.obj (op (1 : Site))).KanComplex ∧
    ∃ (G : Siteᵒᵖ ⥤ SSet) (η : LTarget ⟶ G)
      (f g : SphereMaps 0 (mark originalMark).hom.left (sourcePoint ≫ localMap)),
      IsLocalEquivalence topology η ∧
      SphereRel (postSphere f η) (postSphere g η) ∧ (postSphere f η).val ≠ (postSphere g η).val ∧
      ∃ (b : Marked stage) (r : b ⟶ originalMark),
        (markedSource stage 0 (sourcePoint ≫ localMap)).map r.op (Quot.mk _ f) =
          (markedSource stage 0 (sourcePoint ≫ localMap)).map r.op (Quot.mk _ g) := by
  obtain ⟨M, hcof, hw, _⟩ := exists_localModelStructure topology
  let := M
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) (terminal.from LTarget)
  have hG : IsFibrant d.Z := by
    rw [isFibrant_iff, ← terminal.hom_ext d.p (terminal.from d.Z), fibration_iff]
    exact d.hp
  have hη : IsLocalEquivalence topology d.i := by
    change localEquivalences topology d.i
    rw [← hw]
    exact d.hi.2
  have hmono : Mono d.i := by
    apply (NatTrans.mono_iff_mono_app d.i).2
    have hc := d.hi.1
    rw [hcof, injectiveCofibrations_iff] at hc
    exact fun T => (SSet.modelCategoryQuillen.cofibration_iff _).1 (hc T)
  let v := sourcePoint ≫ localMap
  let f := constantSphere 0 (mark originalMark).hom.left v
  obtain ⟨g, hg⟩ := exists_movingSphere
  have hf : presheafTensorMapRight Upper freeVertex ≫ f.val = localTop ≫ localMap := by
    change (presheafTensorMapRight Upper freeVertex ≫
      presheafTensorFst Upper (QuotientSphere 0) ≫ (mark originalMark).hom.left ≫ sourcePoint) ≫
      localMap = localTop ≫ localMap
    congr 1
    ext T : 2
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let := (mappingAugmentation topology M hcof hw hG
    ((ObjectClass.split topology (1 : Site)).isHypercover _ originalMark.obj.left.property)).2.1
  have h :
      (markedReplacement d.i).app (op originalMark) (Quot.mk _ f) =
        (markedReplacement d.i).app (op originalMark) (Quot.mk _ g) := by
    rw [markedReplacement_app_mk, markedReplacement_app_mk]
    apply (sphereZeroClassesEquiv _ _).injective
    rw [sphereZeroClassesEquiv_mk, sphereZeroClassesEquiv_mk]
    let e := transposeAt Upper interval (localBot ≫ d.i)
    apply π₀.sound
    refine Edge.mk (SSet.yonedaEquiv e) ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← transposeAt_parameter, ← transposeAt_parameter]
      change SSet.yonedaEquiv (transposeAt Upper point
        (presheafTensorMapRight Upper firstVertex ≫ localBot ≫ d.i)) =
        SSet.yonedaEquiv (transposeAt Upper point (presheafTensorMapRight Upper freeVertex ≫ f.val ≫ d.i))
      simpa only [Category.assoc] using congrArg
        (fun k : presheafTensor Upper point ⟶ LTarget =>
          SSet.yonedaEquiv (transposeAt Upper point (k ≫ d.i))) (relativeSquare.symm.trans hf.symm)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← transposeAt_parameter, ← transposeAt_parameter]
      change SSet.yonedaEquiv (transposeAt Upper point
        (presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ localBot ≫ d.i)) =
        SSet.yonedaEquiv (transposeAt Upper point (presheafTensorMapRight Upper freeVertex ≫ g.val ≫ d.i))
      simpa only [Category.assoc] using congrArg
        (fun k : presheafTensor Upper point ⟶ LTarget =>
          SSet.yonedaEquiv (transposeAt Upper point (k ≫ d.i))) hg.symm
  have hF := localFibrancyFromCover LTarget coherentIso_kanComplex
  refine ⟨hF, not_pointwiseKan, d.Z, d.i, f, g, hη,
    sphereRel_of_markedReplacement_class_eq topology M hcof hw hG d.i _ h, ?_,
    markedReplacement_inj_refine_of_locallyFibrant M hcof hw d.i hG hη hF _ _ _ h⟩
  intro he
  have hfg := (cancel_mono d.i).1 he
  have hfree := congrArg (presheafTensorMapRight Upper freeVertex ≫ ·) hfg
  rw [hf, hg] at hfree
  apply noStrictVertexLift (𝟙 Upper) StrictLocalAcyclic.id localTop
  change localTop ≫ localMap =
    ((diagramTensorBifunctor Siteᵒᵖ).map (𝟙 Upper)).app point ≫ bVertex
  rwa [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The replacement cylinder has distinct endpoints on the original mark. -/
theorem moving_marked_fixedSide_readback :
    LocalHornLifts topology (terminal.from LTarget) ∧
    ¬ (LTarget.obj (op (1 : Site))).KanComplex ∧
    ∃ (G : Siteᵒᵖ ⥤ SSet) (η : LTarget ⟶ G)
      (f g : SphereMaps 0 (mark originalMark).hom.left (sourcePoint ≫ localMap)),
      IsLocalEquivalence topology η ∧
      SphereRel (postSphere f η) (postSphere g η) ∧ (postSphere f η).val ≠ (postSphere g η).val := by
  obtain ⟨hF, hKan, G, η, f, g, hη, hrel, hne, _⟩ := moving_marked_injectivity
  exact ⟨hF, hKan, G, η, f, g, hη, hrel, hne⟩

/-- The original moving interval in the non-Kan coefficient supplies the chosen
path for the positive-degree comparison after replacement. The degree-zero
comparison takes the constant sphere to the component of its other endpoint. -/
theorem moving_markedLocallyFibrantComparison (n : ℕ) :
    ¬ (LTarget.obj (op (1 : Site))).KanComplex ∧
    ∃ (G : Siteᵒᵖ ⥤ SSet) (η : LTarget ⟶ G), IsLocalEquivalence topology η ∧
      let v := sourcePoint ≫ localMap
      let p : BaseMap (1 : Site) G _⦋0⦌ := bVertex ≫ η
      let d := pointPathOfPrism (localBot ≫ η)
      pathEnd d 0 = simplicialPresheafMappingVertexEquiv stage.obj.left G (v ≫ η) ∧
      pathEnd d 1 = pointRestriction stage p ∧ pathEnd d 0 ≠ pathEnd d 1 ∧
      Nonempty (ColimitCocone (markedSource stage (n + 1) v)) ∧
      ∃ (T : ColimitCocone (markedSource stage 0 v)) (hp : T.cocone.pt = π₀ (BaseMap (1 : Site) G)),
        Eq.mp hp (T.cocone.ι.app (op originalMark)
          (Quot.mk _ (constantSphere 0 (mark originalMark).hom.left v))) = π₀.mk p := by
  obtain ⟨M, hcof, hw, _⟩ := exists_localModelStructure topology
  let := M
  let R := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) (terminal.from LTarget)
  have hG : IsFibrant R.Z := by
    rw [isFibrant_iff, ← terminal.hom_ext R.p (terminal.from R.Z), fibration_iff]
    exact R.hp
  have hη : IsLocalEquivalence topology R.i := by
    change localEquivalences topology R.i
    rw [← hw]
    exact R.hi.2
  have hmono : Mono R.i := by
    apply (NatTrans.mono_iff_mono_app R.i).2
    have hc := R.hi.1
    rw [hcof, injectiveCofibrations_iff] at hc
    exact fun T => (SSet.modelCategoryQuillen.cofibration_iff _).1 (hc T)
  let v := sourcePoint ≫ localMap
  let p : BaseMap (1 : Site) R.Z _⦋0⦌ := bVertex ≫ R.i
  let H := localBot ≫ R.i
  let d := pointPathOfPrism H
  have d₀ : pathEnd d 0 = (localTop ≫ localMap) ≫ R.i := by
    rw [pathEnd_pointPathOfPrism, ← stdSimplex.δ_one_eq_const]
    change presheafTensorMapRight Upper firstVertex ≫ (localBot ≫ R.i) = _
    rw [← Category.assoc, ← relativeSquare]
  have d₁ : pathEnd d 1 = bVertex ≫ R.i := by
    rw [pathEnd_pointPathOfPrism, ← stdSimplex.δ_zero_eq_const]
    change presheafTensorMapRight Upper (stdSimplex.δ (0 : Fin 2)) ≫ (localBot ≫ R.i) = _
    rw [← Category.assoc]
  have h₀ : pathEnd d 0 = simplicialPresheafMappingVertexEquiv stage.obj.left R.Z (v ≫ R.i) := by
    have ht : localTop = presheafTensorFst Upper point ≫ sourcePoint := by
      ext T : 2
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [d₀, simplicialPresheafMappingVertexEquiv_apply, ht]
    simp only [v, Category.assoc]
    rfl
  have h₁ : pathEnd d 1 = pointRestriction stage p := by
    change pathEnd d 1 = (simplicialPresheafMappingPrecomp R.Z (𝟙 Upper)).app (op ⦋0⦌) p
    rw [d₁, simplicialPresheafMappingPrecomp_id, NatTrans.id_app, types_id_apply]
  have hne : pathEnd d 0 ≠ pathEnd d 1 := by
    intro he
    have h := (cancel_mono R.i).1 (d₀.symm.trans (he.trans d₁))
    apply noStrictVertexLift (𝟙 Upper) StrictLocalAcyclic.id localTop
    change localTop ≫ localMap = ((diagramTensorBifunctor Siteᵒᵖ).map (𝟙 Upper)).app point ≫ bVertex
    rwa [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  let e := (simplicialPresheafMappingHomEquiv _ _ _).symm H
  let path : RepresentsBasepoint v R.i p := Edge.mk (SSet.yonedaEquiv e) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp]
    exact (pathEnd_pointPathVertex e 0).symm.trans h₀) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp]
    exact (pathEnd_pointPathVertex e 1).symm.trans h₁)
  have hF := localFibrancyFromCover LTarget coherentIso_kanComplex
  let T := zeroMarkedLocalComparison_of_locallyFibrant M hcof hw R.i v hG hη hF
  let T' := pointedMarkedLocalComparison_of_locallyFibrant M hcof hw R.i v hG n p d h₀ h₁ hη hF
  exact ⟨not_pointwiseKan, R.Z, R.i, hη, h₀, h₁, hne, ⟨T'⟩, T, rfl,
    zeroMarkedLocalComparison_of_locallyFibrant_constant M hcof hw R.i v hG hη hF originalMark path⟩

section Positive

open LeanFormalizations.Quasicategories

private abbrev Circle := QuotientSphere.{0} 1
private abbrev circlePoint : point ⟶ Circle := quotientSpherePoint 1

private abbrev circleCoefficient : Siteᵒᵖ ⥤ SSet.{0} :=
  reverse ⋙ ComposableArrows.mk₁ (fst interval Circle ≫ forward)

private theorem circleCoefficient_not_kan :
    ¬ (circleCoefficient.obj (op (1 : Site))).KanComplex := by
  intro h
  apply not_kanComplex_stdSimplex_one
  apply (kanComplex_iff_hornFilling interval).2
  intro n k a
  let s : interval ⟶ interval ⊗ Circle :=
    CartesianMonoidalCategory.lift (𝟙 interval) (stdSimplex.isTerminalObj₀.from _ ≫ circlePoint)
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling _).1 h n k (a ≫ s)
  refine ⟨l ≫ fst interval Circle, ?_⟩
  rw [← Category.assoc, hl, Category.assoc, lift_fst, Category.comp_id]

private def upperFamily {K : SSet.{0}} (k : K ⟶ interval ⊗ Circle) :
    presheafTensor Upper K ⟶ circleCoefficient where
  app T :=
    { app d := ↾fun z => (k ≫ circleCoefficient.map z.1.op).app d z.2
      naturality d e θ := by
        ext z
        exact ConcreteCategory.congr_hom ((k ≫ circleCoefficient.map z.1.op).naturality θ) z.2 }
  naturality T W h := by
    ext d z
    change (k ≫ circleCoefficient.map (h.unop ≫ z.1).op).app d z.2 =
      (circleCoefficient.map h).app d ((k ≫ circleCoefficient.map z.1.op).app d z.2)
    rw [op_comp, Functor.map_comp, ← Category.assoc]
    rfl

private abbrev upperBase : point ⟶ interval ⊗ Circle :=
  CartesianMonoidalCategory.lift firstVertex circlePoint

private def circleBase : stage.obj.left ⟶ circleCoefficient :=
  (simplicialPresheafMappingVertexEquiv Upper circleCoefficient).symm (upperFamily upperBase)

private abbrev upperLoop : Circle ⟶ interval ⊗ Circle :=
  CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _ ≫ firstVertex) (𝟙 Circle)

private abbrev upperConstant : Circle ⟶ interval ⊗ Circle :=
  stdSimplex.isTerminalObj₀.from _ ≫ upperBase

private theorem circleSphere_point (k : Circle ⟶ interval ⊗ Circle)
    (hk : circlePoint ≫ k = upperBase) :
    presheafTensorMapRight Upper circlePoint ≫ upperFamily k =
      pulledPoint (mark originalMark).hom.left circleBase := by
  change presheafTensorMapRight Upper circlePoint ≫ upperFamily k =
    presheafTensorFst Upper point ≫ 𝟙 Upper ≫ circleBase
  rw [Category.id_comp, ← simplicialPresheafMappingVertexEquiv_apply,
    circleBase, Equiv.apply_symm_apply, ← hk]
  rfl

private def circleLoop : SphereMaps 1 (mark originalMark).hom.left circleBase :=
  ⟨upperFamily upperLoop, circleSphere_point _ (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (circlePoint ≫ stdSimplex.isTerminalObj₀.from Circle) (𝟙 point), Category.id_comp]
    · simp)⟩

private def circleConstant : SphereMaps 1 (mark originalMark).hom.left circleBase :=
  ⟨upperFamily upperConstant, circleSphere_point _ (by
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (circlePoint ≫ stdSimplex.isTerminalObj₀.from Circle) (𝟙 point), Category.id_comp])⟩

private theorem circleSpheres_ne : circleLoop.val ≠ circleConstant.val := by
  let x := stdSimplex.objMk (m := op ⦋1⦌) (n := ⦋1⦌) .id
  let z := (sphereIn 1).app (op ⦋1⦌) x
  let e := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋1⦌)
  let po := (spherePushout 1).map e
  intro h
  have he := congrArg (fun a : presheafTensor Upper Circle ⟶ circleCoefficient =>
    ((a.app (op (1 : Site))).app (op ⦋1⦌) (𝟙 (1 : Site), z)).2) h
  let m := op ⦋1⦌
  let i := (𝟙 (1 : Site)).op
  change ((upperLoop ≫ circleCoefficient.map i).app m z).2 =
    ((upperConstant ≫ circleCoefficient.map i).app m z).2 at he
  have hid : (circleCoefficient.map i : interval ⊗ Circle ⟶ interval ⊗ Circle) =
      𝟙 (interval ⊗ Circle) := circleCoefficient.map_id _
  rw [hid, Category.comp_id, Category.comp_id] at he
  have hp : (e.map (sphereIn 1)) x =
      (e.map circlePoint) ((stdSimplex.isTerminalObj₀.from Circle).app m z) := he
  have hinj : Function.Injective (e.map (boundary.{0} 1).ι) := Subtype.val_injective
  obtain ⟨a, ha, _⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    po.isColimit hinj _ _).1 hp
  change a.val = x at ha
  apply stdSimplex.notMem_boundary 1
  rw [← show x = stdSimplex.objMk (m := op ⦋1⦌) (n := ⦋1⦌) .id from rfl, ← ha]
  exact a.property

private theorem circleSpheres_cover :
    presheafTensorMapLeft cover Circle ≫ circleLoop.val =
      presheafTensorMapLeft cover Circle ≫ circleConstant.val := by
  ext T d z
  obtain ⟨T⟩ := T
  fin_cases T
  · change (upperLoop ≫ circleCoefficient.map (homOfLE (by decide : (0 : Site) ≤ 1)).op).app d z.2 =
      (upperConstant ≫ circleCoefficient.map (homOfLE (by decide : (0 : Site) ≤ 1)).op).app d z.2
    change (upperLoop ≫ fst interval Circle ≫ forward).app d z.2 =
      (upperConstant ≫ fst interval Circle ≫ forward).app d z.2
    simp only [lift_fst_assoc, Category.assoc]
  · exact ((by decide : ¬ (1 : Site) ≤ 0) (leOfHom z.1)).elim

private theorem circleCover_split : IsSplitHypercover topology cover :=
  ⟨⟨coverAcyclic, HypercoverFiniteRefinementExample.Split.levels_coprod 0⟩,
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover (0 : Site) topology).2⟩

private abbrev circleCoverStage : HypercoverIndex.Index (ObjectClass.split topology (1 : Site)) :=
  ofAugmentation _ cover circleCover_split

private abbrev circleCoverArrow : circleCoverStage ⟶ stage :=
  ObjectProperty.homMk (Over.homMk cover (Category.comp_id _))

private abbrev circleCoverMark : Marked stage := marked circleCoverArrow coverAcyclic

private abbrev circleCoverRefinement : circleCoverMark ⟶ originalMark :=
  ObjectProperty.homMk (Over.homMk circleCoverArrow (Category.comp_id _))

private abbrev upperPrism : interval ⟶ interval ⊗ Circle :=
  CartesianMonoidalCategory.lift (𝟙 interval) (stdSimplex.isTerminalObj₀.from _ ≫ circlePoint)

private theorem upperPrism_start : firstVertex ≫ upperPrism = upperBase := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext
        (firstVertex ≫ stdSimplex.isTerminalObj₀.from interval) (𝟙 point), Category.id_comp]

private theorem circleReplacement_class_eq
    (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
    (hc : letI := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet)
    (hw : letI := M; weakEquivalences (Siteᵒᵖ ⥤ SSet) = localEquivalences topology)
    {R : Siteᵒᵖ ⥤ SSet} (η : circleCoefficient ⟶ R) (hR : letI := M; IsFibrant R) :
    (markedReplacement η).app (op originalMark) (Quot.mk _ circleLoop) =
      (markedReplacement η).app (op originalMark) (Quot.mk _ circleConstant) := by
  let w := circleBase ≫ η
  let aug (a : HypercoverIndex.Index (ObjectClass.split topology (1 : Site))) :=
    mappingAugmentation topology M hc hw hR
      ((ObjectClass.split topology (1 : Site)).isHypercover _ a.property)
  let hKan (a : HypercoverIndex.Index (ObjectClass.split topology (1 : Site))) := (aug a).2.1
  let d := pointPathOfPrism (upperFamily upperPrism ≫ η)
  have hstart : pathEnd d 0 = simplicialPresheafMappingVertexEquiv Upper R w := by
    rw [pathEnd_pointPathOfPrism, ← stdSimplex.δ_one_eq_const, ← Category.assoc]
    change upperFamily (firstVertex ≫ upperPrism) ≫ η =
      simplicialPresheafMappingVertexEquiv Upper R w
    rw [upperPrism_start, simplicialPresheafMappingVertexEquiv_apply, ← Category.assoc]
    have hbase : presheafTensorFst Upper point ≫ circleBase = upperFamily upperBase :=
      Equiv.apply_symm_apply (simplicialPresheafMappingVertexEquiv Upper circleCoefficient) _
    exact congrArg (· ≫ η) hbase.symm
  let chart := markedSphereStartIso stage 0 w hKan d hstart
  let r := circleCoverRefinement
  let : (simplicialPresheafMappingSpace Upper R).KanComplex := (aug circleCoverStage).1
  let : (simplicialPresheafMappingSpace V R).KanComplex := hKan circleCoverStage
  have hequiv : HasSimplicialHomotopyInverse (simplicialPresheafMappingPrecomp R cover) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
      ((categoricalEquivalences_iff_kanComplex_and_isIso _).2
        ⟨inferInstance, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
          (aug circleCoverStage).2.2⟩)
  have hinj : Function.Injective ((markedPathStart stage 0 d).map r.op) :=
    (SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse (n := 0)
      hequiv _ (markedEnd_natural r d 0)).1
  let x : (markedSource stage 1 w).obj (op originalMark) := Quot.mk _ (postSphere circleLoop η)
  let y : (markedSource stage 1 w).obj (op originalMark) := Quot.mk _ (postSphere circleConstant η)
  have hrestrict : (markedSource stage 1 w).map r.op x =
      (markedSource stage 1 w).map r.op y := by
    dsimp only [x, y]
    rw [markedSource_map_mk, markedSource_map_mk]
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    simp only [markedPullback_val, postSphere, ← Category.assoc]
    exact congrArg (· ≫ η) circleSpheres_cover
  rw [markedReplacement_app_mk, markedReplacement_app_mk]
  apply (ConcreteCategory.bijective_of_isIso (chart.hom.app (op originalMark))).1
  apply hinj
  exact (ConcreteCategory.congr_hom (chart.hom.naturality r.op) x).symm.trans
    ((congrArg (chart.hom.app (op circleCoverMark) ·) hrestrict).trans
      (ConcreteCategory.congr_hom (chart.hom.naturality r.op) y))

/-- The two based one-spheres differ on the upper representable, and their
restrictions to the lower cover agree. Their images remain distinct as maps
in the local-model fibrant replacement, where their classes agree by a
homotopy fixing the basepoint. Marked injectivity refines the original
identity augmentation. -/
theorem moving_marked_positive_injectivity :
    LocalHornLifts topology (terminal.from circleCoefficient) ∧
    ¬ (circleCoefficient.obj (op (1 : Site))).KanComplex ∧
    ∃ (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
      (_ : letI := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet)
      (_ : letI := M; weakEquivalences (Siteᵒᵖ ⥤ SSet) = localEquivalences topology)
      (R : Siteᵒᵖ ⥤ SSet) (η : circleCoefficient ⟶ R)
      (f g : SphereMaps 1 (mark originalMark).hom.left circleBase),
      (letI := M; IsFibrant R) ∧ IsLocalEquivalence topology η ∧
      (postSphere f η).val ≠ (postSphere g η).val ∧
      SphereRel (postSphere f η) (postSphere g η) ∧
      (markedReplacement η).app (op originalMark) (Quot.mk _ f) =
        (markedReplacement η).app (op originalMark) (Quot.mk _ g) ∧
      ∃ (b : Marked stage) (r : b ⟶ originalMark),
        (markedSource stage 1 circleBase).map r.op (Quot.mk _ f) =
          (markedSource stage 1 circleBase).map r.op (Quot.mk _ g) := by
  obtain ⟨M, hc, hw, _⟩ := exists_localModelStructure topology
  let := M
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from circleCoefficient)
  have hR : IsFibrant d.Z := by
    rw [isFibrant_iff, ← terminal.hom_ext d.p (terminal.from d.Z), fibration_iff]
    exact d.hp
  have hη : IsLocalEquivalence topology d.i := by
    change localEquivalences topology d.i
    rw [← hw]
    exact d.hi.2
  have hmono : Mono d.i := by
    apply (NatTrans.mono_iff_mono_app d.i).2
    have hi := d.hi.1
    rw [hc, injectiveCofibrations_iff] at hi
    exact fun T => (SSet.modelCategoryQuillen.cofibration_iff _).1 (hi T)
  have hF := localFibrancyFromCover circleCoefficient coherentIso_kanComplex
  have heq := circleReplacement_class_eq M hc hw d.i hR
  refine ⟨hF, circleCoefficient_not_kan, M, hc, hw, d.Z, d.i, circleLoop, circleConstant,
    hR, hη, fun e => circleSpheres_ne ((cancel_mono d.i).1 e),
    sphereRel_of_markedReplacement_class_eq topology M hc hw hR d.i _ heq, heq, ?_⟩
  exact markedReplacement_inj_refine_of_locallyFibrant M hc hw d.i hR hη hF _ _ _ heq

end Positive

end

end HigherToposTheory.LocalHornLiftingExample

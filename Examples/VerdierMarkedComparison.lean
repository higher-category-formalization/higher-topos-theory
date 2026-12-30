module

import HigherToposTheory.Chapter7.VerdierMarkedComparison
import all HigherToposTheory.Chapter7.VerdierBasepoint
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all Examples.VerdierBasepoint
import Examples.HypercoverFiniteRefinement
import all Examples.HypercoverLocalHornRefinement
import all Examples.VerdierLocalHornRefinement
import all HigherToposTheory.Chapter7.VerdierSphereCoordinates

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
open VerdierRelativeLifting.MovingExample (point interval firstVertex)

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

end

end HigherToposTheory.LocalHornLiftingExample

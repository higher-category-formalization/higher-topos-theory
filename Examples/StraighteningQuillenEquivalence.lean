module

import HigherToposTheory.Chapter2.StraighteningQuillenEquivalence
import HigherToposTheory.Chapter2.OrdinalStraighteningQuillenEquivalence
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization

/-!
# Moving example for HTT Theorem 2.2.1.2

Over the non-quasicategory base `S = Λ[2, 1]`, composing the inner-horn inclusion
`(horn 2 1).ι : Λ[2, 1] ⟶ Δ[2]` with the canonical ordinal augmentation
`coherentRealizationOrdinalAugmentation 2 : C[Δ[2]] ⟶ [2]` yields a geometric
equivalence `φ : C[Λ[2, 1]] ⟶ [2]`.

We instantiate both the presheaf form (`exists_coherentStraighteningQuillenEquivalence`)
and the literal covariant printed form (`exists_straighteningQuillenEquivalence`) of
HTT Theorem 2.2.1.2 on `φ` (and its double-opposite covariant form `φCov : C[Λ[2, 1]] ⟶ Cᵒᵖ`),
together with a genuinely moving (nonconstant) projectively fibrant diagram `moving`
whose values at the three vertices `0, 1, 2` are `Bool`, `PUnit`, and `PEmpty`. We prove
that `Un_φ(moving)` is a right fibration over `Λ[2, 1]` whose strict fibers over the three
vertices of `Λ[2, 1]` are empty at `2`, nonempty at `1`, and have two distinct vertices at
`0`, and that the counit `St_φ(Un_φ(moving)) ⟶ moving` is a projective weak equivalence.

We also include a witness for the genuine non-isomorphism geometric equivalence
`aug₂ := coherentRealizationOrdinalAugmentation 2 : C[Δ[2]] ⟶ [2]`, proving
`¬ IsIso aug₂` (since the direct and composite paths `0 → 2` are distinct vertices in
`C[Δ[2]](0, 2)` while `[2](0, 2)` is a single point) alongside its Quillen equivalence
from `exists_coherentStraighteningQuillenEquivalence`.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
open MorphismProperty Opposite SSet
open HigherToposTheory
open HigherToposTheory.OrdinalStraighteningQuillen
  (Ordinal Base Diagram ordinalDiagramEquivalence ordinalDiagramEquivalence_inverse_value)
open LeanFormalizations.Quasicategories
  (rightFibrations rightMappingSingular subdivisionCollapseQuotientMap
    rightMappingRealizationStdSimplexIso)
open LeanFormalizations.Quasicategories.SimplicialComponents (of)
open scoped Simplicial SSet.modelCategoryQuillen SimplicialSelfEnrichment

namespace HigherToposTheory.Examples.StraighteningQuillenEquivalence

noncomputable section

private abbrev S : SSet.{0} := Λ[2, 1]
private abbrev hornInc : S ⟶ (Δ[2] : SSet.{0}) := (horn.{0} 2 1).ι

/-- The composite labeling functor `C[Λ[2, 1]] ⟶ C[Δ[2]] ⟶ [2]`. -/
private abbrev φ : coherentRealization.obj S ⟶ Base.{0} 2 :=
  coherentRealization.map hornInc ≫ coherentRealizationOrdinalAugmentation.{0} 2

private theorem isGeometricEquivalence_comp {A B C : SmallSimplicialCategory.{0}}
    (F : A ⟶ B) (G : B ⟶ C)
    (hF : SimplicialFunctor.IsGeometricEquivalence F)
    (hG : SimplicialFunctor.IsGeometricEquivalence G) :
    SimplicialFunctor.IsGeometricEquivalence (F ≫ G) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff] at hF hG ⊢
  refine ⟨fun x y ↦ ?_, ?_⟩
  · let Q := simplicialGeometricWeakEquivalences.{0}.Q
    change IsIso (Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y)))
    rw [Q.map_comp]
    let := hF.1 x y
    let := hG.1 (F.obj x) (F.obj y)
    infer_instance
  · have h1 := (SimplicialFunctor.isEssentiallySurjective_iff_geometric F).1 hF.2
    have h2 := (SimplicialFunctor.isEssentiallySurjective_iff_geometric G).1 hG.2
    apply (SimplicialFunctor.isEssentiallySurjective_iff_geometric (F ≫ G)).2
    constructor
    intro c
    obtain ⟨b, ⟨eb⟩⟩ := h2.mem_essImage c
    obtain ⟨a, ⟨ea⟩⟩ := h1.mem_essImage b
    exact ⟨a, ⟨(simplicialGeometricHomotopyFunctor G).forget.mapIso ea ≪≫ eb⟩⟩

private theorem φ_isGeometricEquivalence : SimplicialFunctor.IsGeometricEquivalence φ := by
  have hb : innerAnodyneExtensions hornInc :=
    innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have hcat : SimplicialMap.IsCategoricalEquivalence hornInc :=
    SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hb
  exact isGeometricEquivalence_comp _ _ hcat
    (coherentRealizationOrdinalAugmentation_isGeometricEquivalence 2)

/-! ## A genuinely moving diagram on `[2]` with three distinct homotopy types -/

private abbrev emptySpace : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty
private abbrev pointSpace : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev twoPointSpace : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private abbrev emptyToPoint : emptySpace ⟶ pointSpace :=
  (SimplicialObject.const (Type 0)).map (TypeCat.ofHom PEmpty.elim)

private abbrev includeFalse : pointSpace ⟶ twoPointSpace := SSet.const false

private def toFin3 : Ordinal.{0} 2 ⥤ Fin 3 where
  obj := ULift.down
  map {x y} f := homOfLE (show x.down ≤ y.down from (leOfHom f : x ≤ y))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def movingFunctor : Ordinal.{0} 2 ⥤ SSet.{0} :=
  toFin3 ⋙ ComposableArrows.mk₂ emptyToPoint includeFalse

/-- The genuinely moving contravariant simplicial presheaf on `[2]`:
`0 ↦ Bool`, `1 ↦ PUnit`, `2 ↦ PEmpty`. -/
private abbrev moving : Diagram.{0} 2 :=
  (ordinalDiagramEquivalence 2).inverse.obj movingFunctor

private theorem discreteKan (T : Type) :
    SSet.KanComplex ((SimplicialObject.const (Type 0)).obj T) := by
  let hT : IsTerminal pointSpace := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (isFibrant_iff_of_isTerminal (hT.from _) hT).2 (SSet.fibration_of_const _)

private theorem movingFunctor_kan (i : Ordinal.{0} 2) : (movingFunctor.obj i).KanComplex := by
  rcases i with ⟨i⟩
  fin_cases i
  · exact discreteKan PEmpty
  · exact discreteKan PUnit
  · exact discreteKan Bool

private theorem moving_kan (b : Base.{0} 2) : (moving.presheaf.value b).KanComplex := by
  let r : Fin 3 := (show Ordinal.{0} 2 from b).down
  change (moving.presheaf.value (ULift.up r)).KanComplex
  rw [ordinalDiagramEquivalence_inverse_value]
  exact movingFunctor_kan _

private theorem φ_label (i : Fin 3) :
    coherentUnstraighteningLabel φ (innerHornTwoOneVertex i) = (ULift.up i : Base.{0} 2) := by
  have hv : hornInc.app (op ⦋0⦌) (innerHornTwoOneVertex i) = stdSimplex.obj₀Equiv.symm i := by
    fin_cases i <;> rfl
  change (coherentRealizationOrdinalAugmentation.{0} 2).obj
      ((coherentRealization.map hornInc).obj
        ((coherentRealizationObjectsIso.app S).inv (innerHornTwoOneVertex i))) =
      (ULift.up i : Base.{0} 2)
  have hnat := (congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
    (coherentRealizationObjectsIso.inv.naturality hornInc)) (innerHornTwoOneVertex i)).symm
  change (coherentRealization.map hornInc).obj
      ((coherentRealizationObjectsIso.app S).inv (innerHornTwoOneVertex i)) =
      (coherentRealizationObjectsIso.app Δ[2]).inv
        (hornInc.app (op ⦋0⦌) (innerHornTwoOneVertex i)) at hnat
  rw [hnat, hv]
  exact OrdinalStraighteningQuillen.label_eq i

private abbrev R := rightMappingRealization.{0}

private def generator : (Δ[0] : SSet.{0}) ⟶ R.obj Δ[0] :=
  let chain : PartialOrder.NonemptyFiniteChains (ULift.{0} (Fin 1)) :=
    { finset := {ULift.up 0}
      comparable := fun a b ↦ le_total a.val b.val }
  SSet.const (ComposableArrows.mk₀ chain) ≫ subdivisionCollapseQuotientMap.app ⦋0⦌ ≫
    coherentRightMappingWeightIso.inv.app ⦋0⦌ ≫
    (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app ⦋0⦌

private abbrev unstraightened : Over S := (coherentUnstraighteningFunctor φ).obj moving

private abbrev fiberAt (i : Fin 3) : SSet.{0} :=
  pullback unstraightened.hom (SSet.const (innerHornTwoOneVertex i) : (Δ[0] : SSet.{0}) ⟶ S)

private theorem fiberAt_two_empty : IsEmpty ((fiberAt 2) _⦋0⦌) := by
  constructor
  intro x
  let j := coherentUnstraighteningFunctorFiberIso φ moving (innerHornTwoOneVertex 2)
  let hval : moving.presheaf.value
      (coherentUnstraighteningLabel φ (innerHornTwoOneVertex 2)) = emptySpace := by
    rw [φ_label 2]
    exact ordinalDiagramEquivalence_inverse_value movingFunctor 2
  let y : (Δ[0] : SSet.{0}) ⟶ (rightMappingSingular coherentRealizationObjectsIso).obj
      (moving.presheaf.value (coherentUnstraighteningLabel φ (innerHornTwoOneVertex 2))) :=
    SSet.const x ≫ j.hom
  let t : R.obj (Δ[0] : SSet.{0}) ⟶ emptySpace :=
    (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) _).symm y ≫ eqToHom hval
  exact PEmpty.elim (SSet.yonedaEquiv (generator ≫ t))

private theorem fiberAt_one_nonempty : Nonempty ((fiberAt 1) _⦋0⦌) := by
  let j := coherentUnstraighteningFunctorFiberIso φ moving (innerHornTwoOneVertex 1)
  let hval : moving.presheaf.value
      (coherentUnstraighteningLabel φ (innerHornTwoOneVertex 1)) = pointSpace := by
    rw [φ_label 1]
    exact ordinalDiagramEquivalence_inverse_value movingFunctor 1
  let t : R.obj (Δ[0] : SSet.{0}) ⟶
      moving.presheaf.value (coherentUnstraighteningLabel φ (innerHornTwoOneVertex 1)) :=
    SSet.const PUnit.unit ≫ eqToHom hval.symm
  let y := (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) _) t
  exact ⟨SSet.yonedaEquiv (y ≫ j.inv)⟩

private theorem fiberAt_zero_two_distinct :
    ∃ a b : (fiberAt 0) _⦋0⦌, a ≠ b := by
  let j := coherentUnstraighteningFunctorFiberIso φ moving (innerHornTwoOneVertex 0)
  let hval : moving.presheaf.value
      (coherentUnstraighteningLabel φ (innerHornTwoOneVertex 0)) = twoPointSpace := by
    rw [φ_label 0]
    exact ordinalDiagramEquivalence_inverse_value movingFunctor 0
  let mk (c : Bool) : (fiberAt 0) _⦋0⦌ :=
    let t : R.obj (Δ[0] : SSet.{0}) ⟶
        moving.presheaf.value (coherentUnstraighteningLabel φ (innerHornTwoOneVertex 0)) :=
      SSet.const c ≫ eqToHom hval.symm
    let y := (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) _) t
    SSet.yonedaEquiv (y ≫ j.inv)
  refine ⟨mk false, mk true, fun h ↦ Bool.false_ne_true ?_⟩
  have hconst : (SSet.const (mk false) : (Δ[0] : SSet.{0}) ⟶ fiberAt 0) ≫ j.hom =
      (SSet.const (mk true) : (Δ[0] : SSet.{0}) ⟶ fiberAt 0) ≫ j.hom := by
    rw [h]
  have hrec : ∀ c : Bool,
      (SSet.const (mk c) : (Δ[0] : SSet.{0}) ⟶ fiberAt 0) ≫ j.hom =
        (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) _)
          (SSet.const c ≫ eqToHom hval.symm) := by
    intro c
    have hc : (SSet.const (mk c) : (Δ[0] : SSet.{0}) ⟶ fiberAt 0) =
        (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) _)
          (SSet.const c ≫ eqToHom hval.symm) ≫ j.inv :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const (mk c))
    rw [hc, Category.assoc, j.inv_hom_id, Category.comp_id]
  rw [hrec false, hrec true] at hconst
  have ht := (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) _).injective hconst
  have ht' : generator ≫ SSet.const false ≫ eqToHom hval.symm ≫ eqToHom hval =
      generator ≫ SSet.const true ≫ eqToHom hval.symm ≫ eqToHom hval := by
    simpa only [Category.assoc] using congrArg (fun k ↦ generator ≫ k ≫ eqToHom hval) ht
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id, SSet.comp_const] at ht'
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv ht'

/-- Presheaf-form witness for HTT Theorem 2.2.1.2 over the non-quasicategory `Λ[2, 1]`:
`φ : C[Λ[2, 1]] ⟶ [2]` induces a Quillen equivalence; the moving diagram `moving` is
projectively fibrant, its unstraightening is a right fibration over `Λ[2, 1]` whose
strict fibers at vertices `2, 1, 0` are respectively empty, nonempty, and have two distinct
vertices, and its counit `St_φ(Un_φ(moving)) ⟶ moving` is a projective weak equivalence. -/
example :
    ¬ S.Quasicategory ∧
    SimplicialFunctor.IsGeometricEquivalence φ ∧
    ∃ (MS : ModelCategory (Over S)) (MB : ModelCategory (Diagram.{0} 2)),
      letI := MS
      letI := MB
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      cofibrations (Diagram.{0} 2) =
        SimplicialPresheafDiagram.projectiveCofibrations (Base.{0} 2) ∧
      weakEquivalences (Diagram.{0} 2) =
        SimplicialPresheafDiagram.projectiveWeakEquivalences (Base.{0} 2) ∧
      fibrations (Diagram.{0} 2) =
        SimplicialPresheafDiagram.projectiveFibrations (Base.{0} 2) ∧
      (∃ q : IsQuillenAdjunction (coherentStraighteningAdjunction φ),
        q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence) ∧
      IsFibrant moving ∧
      rightFibrations unstraightened.hom ∧
      IsEmpty ((fiberAt 2) _⦋0⦌) ∧
      Nonempty ((fiberAt 1) _⦋0⦌) ∧
      (∃ a b : (fiberAt 0) _⦋0⦌, a ≠ b) ∧
      SimplicialPresheafDiagram.projectiveWeakEquivalences (Base.{0} 2)
        ((coherentStraighteningAdjunction φ).counit.app moving) := by
  obtain ⟨MS, MB, hCS, hWS, hFS, hCB, hWB, hFB, q, hqe⟩ :=
    exists_coherentStraighteningQuillenEquivalence S (Base.{0} 2) φ
  let := MS
  let := MB
  let : ∀ b, (moving.presheaf.value b).KanComplex := moving_kan
  have hfib : IsFibrant moving :=
    (SimplicialPresheafDiagram.isFibrant_iff_kanComplex (Base.{0} 2) hFB moving).2 moving_kan
  have hcounit : SimplicialPresheafDiagram.projectiveWeakEquivalences (Base.{0} 2)
      ((coherentStraighteningAdjunction φ).counit.app moving) := by
    have hcrit := coherentStraightening_weakEquivalenceCriterion φ φ_isGeometricEquivalence
      hCS hWS hCB hWB hFB
    have hUnCof : IsCofibrant unstraightened := by
      rw [isCofibrant_iff, cofibration_iff, hCS]
      exact (contravariantCofibrations_iff _).2 (by
        have hinit : IsInitial (⊥_ Over S).left :=
          initialIsInitial.isInitialObj (Over.forget S) _
        refine ⟨fun {Z} g h _ ↦ ?_⟩
        ext n x
        exact PEmpty.elim ((hinit.to emptySpace).app n (g.app n x)))
    have hId : WeakEquivalence (𝟙 unstraightened) := by
      rw [weakEquivalence_iff]
      exact (weakEquivalences (Over S)).id_mem unstraightened
    have hC : WeakEquivalence ((coherentStraighteningAdjunction φ).counit.app moving) := by
      have h := (hcrit (X := unstraightened) (Y := moving) (𝟙 unstraightened)).1 hId
      rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h
    exact hWB ▸ (weakEquivalence_iff _).1 hC
  exact ⟨not_quasicategory_horn_two_one, φ_isGeometricEquivalence,
    MS, MB, hCS, hWS, hFS, hCB, hWB, hFB, ⟨q, hqe φ_isGeometricEquivalence⟩,
    hfib, (isRightFibration_iff_rightFibrations _).1
      (coherentUnstraighteningFunctor_isRightFibration φ moving),
    fiberAt_two_empty, fiberAt_one_nonempty, fiberAt_zero_two_distinct, hcounit⟩

/-! ## Literal printed covariant form (`Over S ⇄ SimplicialDiagramCategory C`) -/

private abbrev C : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} (Base.{0} 2)ᵒᵖ

set_option backward.isDefEq.respectTransparency false in
private def opOpFunctor : Base.{0} 2 ⟶ EnrichedCat.of SSet.{0} Cᵒᵖ where
  obj x := op (op x)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{0} x y z ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom ≫ (β_ _ _).hom ≫ eComp SSet.{0} x y z
    rw [Category.comp_id, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private abbrev φCov : coherentRealization.obj S ⟶ EnrichedCat.of SSet.{0} Cᵒᵖ :=
  φ ≫ opOpFunctor

private theorem opOpFunctor_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence opOpFunctor := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · change IsIso (simplicialGeometricWeakEquivalences.{0}.Q.map (𝟙 _))
    infer_instance
  · exact ⟨of y.unop.unop, ⟨Iso.refl _⟩⟩

private theorem φCov_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence φCov :=
  isGeometricEquivalence_comp φ opOpFunctor φ_isGeometricEquivalence
    opOpFunctor_isGeometricEquivalence

/-- Covariant printed-form witness for HTT Theorem 2.2.1.2 on `φCov : C[Λ[2, 1]] ⟶ Cᵒᵖ`. -/
example :
    letI := kanQuillenModelCategory.{0}
    ¬ S.Quasicategory ∧
    SimplicialFunctor.IsGeometricEquivalence φCov ∧
    ∃ (MS : ModelCategory (Over S)) (MC : ModelCategory (SimplicialDiagramCategory C)),
      letI := MS
      letI := MC
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      cofibrations (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.projectiveFibrations ∧
      ∃ q : IsQuillenAdjunction (covariantStraighteningAdjunction φCov),
        q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let := kanQuillenModelCategory.{0}
  obtain ⟨MS, MC, hCS, hWS, hFS, hCC, hWC, hFC, q, hqe⟩ :=
    exists_straighteningQuillenEquivalence S C φCov
  exact ⟨not_quasicategory_horn_two_one, φCov_isGeometricEquivalence,
    MS, MC, hCS, hWS, hFS, hCC, hWC, hFC, q, hqe φCov_isGeometricEquivalence⟩

/-! ## Genuine non-isomorphism geometric equivalence `C[Δ[2]] ⟶ [2]` -/

private abbrev aug₂ : coherentRealization.obj (Δ[2] : SSet.{0}) ⟶ Base.{0} 2 :=
  coherentRealizationOrdinalAugmentation.{0} 2

set_option backward.isDefEq.respectTransparency false in
private theorem not_isIso_aug₂ : ¬ IsIso aug₂ := by
  intro hIso
  let : IsIso aug₂ := hIso
  let e : coherentRealization.obj (Δ[2] : SSet.{0}) ≅ Base.{0} 2 := asIso aug₂
  let x₀ := coherentTriangleVertex.{0} 0
  let x₂ := coherentTriangleVertex.{0} 2
  have hMapIso : IsIso (aug₂.map x₀ x₂) := EndpointChain.homMap_isIso e x₀ x₂
  have hSub : Subsingleton ((aug₂.obj x₀ ⟶[SSet.{0}] aug₂.obj x₂) _⦋0⦌) :=
    inferInstanceAs (Subsingleton
      ((show Ordinal.{0} 2 from aug₂.obj x₀) ⟶ (show Ordinal.{0} 2 from aug₂.obj x₂)))
  have hEqImg :
      (stdSimplex.δ (1 : Fin 2) ≫ coherentTriangleHomEdge.{0}) ≫ aug₂.map x₀ x₂ =
      (stdSimplex.δ (0 : Fin 2) ≫ coherentTriangleHomEdge.{0}) ≫ aug₂.map x₀ x₂ :=
    SSet.yonedaEquiv.injective (hSub.elim _ _)
  have hEqEdge :
      stdSimplex.δ (1 : Fin 2) ≫ coherentTriangleHomEdge.{0} =
      stdSimplex.δ (0 : Fin 2) ≫ coherentTriangleHomEdge.{0} :=
    (cancel_mono (aug₂.map x₀ x₂)).1 hEqImg
  rw [coherentTriangleHomEdge_source, coherentTriangleHomEdge_target] at hEqEdge
  have hIsoStd : IsIso ((coherentRealizationStdSimplexIso.inv.app ⦋2⦌).map
      (triangleOrdinalVertex.{0} 0) (triangleOrdinalVertex.{0} 2)) :=
    EndpointChain.homMap_isIso (coherentRealizationStdSimplexIso.{0}.app ⦋2⦌).symm
      (triangleOrdinalVertex 0) (triangleOrdinalVertex 2)
  have hEqVert := (cancel_mono ((coherentRealizationStdSimplexIso.inv.app ⦋2⦌).map
      (triangleOrdinalVertex.{0} 0) (triangleOrdinalVertex.{0} 2))).1 hEqEdge
  rw [← thickeningVertexOfPath_comp] at hEqVert
  have hEqPath := (thickeningEndpointVertices_comp_eq_iff (J := ULift.{0} (Fin 3))
      (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
      (z := triangleOrdinalVertex 2) (by decide) (by decide)).1 hEqVert.symm
  rcases hEqPath with h01 | h12
  · exact absurd (congrArg ULift.down h01) (by decide)
  · exact absurd (congrArg ULift.down h12) (by decide)

/-- Non-isomorphism witness for HTT Theorem 2.2.1.2: `aug₂ : C[Δ[2]] ⟶ [2]` is a geometric
equivalence that is not an isomorphism of simplicial categories, and induces a Quillen
equivalence `Over Δ[2] ⇄ SimplicialPresheafDiagram [2]`. -/
example :
    ¬ IsIso aug₂ ∧
    SimplicialFunctor.IsGeometricEquivalence aug₂ ∧
    ∃ (MS : ModelCategory (Over (Δ[2] : SSet.{0}))) (MB : ModelCategory (Diagram.{0} 2)),
      letI := MS
      letI := MB
      cofibrations (Over (Δ[2] : SSet.{0})) = contravariantCofibrations (Δ[2] : SSet.{0}) ∧
      weakEquivalences (Over (Δ[2] : SSet.{0})) = contravariantHEquivalences (Δ[2] : SSet.{0}) ∧
      fibrations (Over (Δ[2] : SSet.{0})) = contravariantHFibrations (Δ[2] : SSet.{0}) ∧
      cofibrations (Diagram.{0} 2) =
        SimplicialPresheafDiagram.projectiveCofibrations (Base.{0} 2) ∧
      weakEquivalences (Diagram.{0} 2) =
        SimplicialPresheafDiagram.projectiveWeakEquivalences (Base.{0} 2) ∧
      fibrations (Diagram.{0} 2) =
        SimplicialPresheafDiagram.projectiveFibrations (Base.{0} 2) ∧
      ∃ q : IsQuillenAdjunction (coherentStraighteningAdjunction aug₂),
        q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  have hge := coherentRealizationOrdinalAugmentation_isGeometricEquivalence.{0} 2
  obtain ⟨MS, MB, hCS, hWS, hFS, hCB, hWB, hFB, q, hqe⟩ :=
    exists_coherentStraighteningQuillenEquivalence (Δ[2] : SSet.{0}) (Base.{0} 2) aug₂
  exact ⟨not_isIso_aug₂, hge, MS, MB, hCS, hWS, hFS, hCB, hWB, hFB, q, hqe hge⟩

end

end HigherToposTheory.Examples.StraighteningQuillenEquivalence

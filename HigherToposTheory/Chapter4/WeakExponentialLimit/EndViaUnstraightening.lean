module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndRepresentability
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import HigherToposTheory.Chapter4.CoherentUnstraighteningEquivalence
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
import all HigherToposTheory.Chapter4.CoherentUnstraighteningEquivalence
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# The mapping objects of the two-variable end

The first step of [GHN Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16)
identifies the end with the mapping space over the two-variable base.
We use the right-fibration convention, so this base is `K × Kᵒᵖ`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open EnrichedCategory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial CategoryTheory.Prod SimplicialUnstraightening SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K C : SSet.{u}} (Z E : K ⟶ C)

/-- The map of the two-variable bases in the GHN comparison. -/
def endBaseMap : K ⨯ K.op ⟶ C ⨯ C.op :=
  prod.lift (prod.fst ≫ Z) (prod.snd ≫ opFunctor.map E)

@[reassoc]
theorem twistedArrowProjection_endBaseMap :
    twistedArrowProjection K ≫ endBaseMap Z E =
      prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E) := by
  apply prod.hom_ext
  · simp only [Category.assoc, endBaseMap, prod.lift_fst, twistedArrowProjection_fst_assoc]
  · simp only [Category.assoc, endBaseMap, prod.lift_snd, twistedArrowProjection_snd_assoc]

/-- The original two-variable source fibration. -/
abbrev endSourceFibration (K : SSet.{u}) : Over (K ⨯ K.op) :=
  Over.mk (twistedArrowProjection K)

/-- The original two-variable target fibration, pulled back along the
specified diagrams on the two factors. -/
abbrev endTargetFibration : Over (K ⨯ K.op) :=
  Over.mk (pullback.snd (twistedArrowProjection C) (endBaseMap Z E))

theorem rightFibrations_endSource [K.Quasicategory] :
    rightFibrations (endSourceFibration K).hom :=
  rightFibrations_twistedArrowProjection K

theorem rightFibrations_endTarget [C.Quasicategory] :
    rightFibrations (endTargetFibration Z E).hom :=
  rightFibrations.pullback_snd _ _ (rightFibrations_twistedArrowProjection C)

/-- A family in the literal end is a family of slice maps between the two
original right fibrations, with exactly the same simplicial parameter. -/
def endFamilyEquiv (T : SSet.{u}) :
    (T ⟶ comparisonEnd Z E) ≃ SliceParameterizedMap (endSourceFibration K)
      (endTargetFibration Z E) T :=
  (sectionSpaceHomEquiv (twistedArrowProjection C)
    (prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E)) T).trans
  { toFun := fun f ↦
      ⟨pullback.lift f.val (fst _ _ ≫ twistedArrowProjection K)
        (by
          change f.val ≫ _ = (fst (twistedArrow K) T ≫ twistedArrowProjection K) ≫ _
          rw [f.property, Category.assoc, twistedArrowProjection_endBaseMap]),
        pullback.lift_snd _ _ _⟩
    invFun := fun f ↦ ⟨f.val ≫ pullback.fst _ _, by
      have hf : f.val ≫ pullback.snd _ _ = fst (twistedArrow K) T ≫
          twistedArrowProjection K := f.property
      rw [Category.assoc, pullback.condition, ← Category.assoc, hf,
        Category.assoc, twistedArrowProjection_endBaseMap]⟩
    left_inv := fun f ↦ Subtype.ext (pullback.lift_fst _ _ _)
    right_inv := fun f ↦ Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans f.property.symm)) }

theorem endFamilyEquiv_comp_parameter {T L : SSet.{u}} (f : T ⟶ L)
    (s : L ⟶ comparisonEnd Z E) :
    endFamilyEquiv Z E T (f ≫ s) = (endFamilyEquiv Z E L s).reparameterize f := by
  apply Subtype.ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ = (_ ◁ f ≫ pullback.lift _ _ _) ≫
      pullback.fst _ _
    simp only [pullback.lift_fst, Category.assoc]
    exact sectionSpaceHomEquiv_comp_parameter _ _ s f
  · change pullback.lift _ _ _ ≫ pullback.snd _ _ = (_ ◁ f ≫ pullback.lift _ _ _) ≫
      pullback.snd _ _
    simp only [pullback.lift_snd, Category.assoc]
    change _ = twistedArrow K ◁ f ≫ fst (twistedArrow K) L ≫ twistedArrowProjection K
    exact (whiskerLeft_fst_assoc _ _ _).symm

/-- The literal end identifies with the enriched mapping object over the
original two-variable base. -/
@[expose] def endSliceMappingIso :
    comparisonEnd Z E ≅ sliceEnrichedMapping (endSourceFibration K) (endTargetFibration Z E) :=
  NatIso.ofComponents
    (fun d ↦ (SSet.yonedaEquiv.symm.trans (endFamilyEquiv Z E (stdSimplex.obj d.unop))).toIso)
    (by
      intro d e r
      apply ConcreteCategory.hom_ext
      intro s
      change endFamilyEquiv Z E _ (SSet.yonedaEquiv.symm ((comparisonEnd Z E).map r s)) =
        (endFamilyEquiv Z E _ (SSet.yonedaEquiv.symm s)).reparameterize (stdSimplex.map r.unop)
      have hr : stdSimplex.map r.unop ≫ SSet.yonedaEquiv.symm s =
          SSet.yonedaEquiv.symm ((comparisonEnd Z E).map r s) := by
        simpa only [Quiver.Hom.op_unop] using SSet.yonedaEquiv_symm_naturality_left r.unop s
      rw [← hr, endFamilyEquiv_comp_parameter])

/-- On every simplex the comparison is the actual pullback lift. -/
theorem endSliceMappingIso_hom_app (d : SimplexCategoryᵒᵖ)
    (s : (comparisonEnd Z E).obj d) :
    (endSliceMappingIso Z E).hom.app d s = endFamilyEquiv Z E _ (SSet.yonedaEquiv.symm s) :=
  rfl

/-- The slice comparison preserves the original map to the twisted-arrow
simplicial set of `C` on the entire family. -/
theorem endFamilyEquiv_fst {T : SSet.{u}} (s : T ⟶ comparisonEnd Z E) :
    (endFamilyEquiv Z E T s).val ≫
        pullback.fst (twistedArrowProjection C) (endBaseMap Z E) =
      (sectionSpaceHomEquiv (twistedArrowProjection C)
        (prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E)) T s).val :=
  pullback.lift_fst _ _ _

theorem endFamilyEquiv_edgeAt (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (b : K _⦋1⦌) :
    ((endFamilyEquiv Z E _ s).val ≫ pullback.fst (twistedArrowProjection C) (endBaseMap Z E)).app
      (op ⦋0⦌) (b, stdSimplex.obj₀Equiv.symm 0) = MappingEnd.edgeAt s b :=
  congrArg (fun (f : twistedArrow K ⊗ (Δ[0] : SSet.{u}) ⟶ twistedArrow C) ↦
    f.app (op ⦋0⦌) (b, stdSimplex.obj₀Equiv.symm 0)) (endFamilyEquiv_fst Z E s)

/-- The chosen identity, viewed in the strict end fiber at its original diagram. -/
abbrev endIdentityInFiber : (Δ[0] : SSet.{u}) ⟶ comparisonEnd E E :=
  SSet.yonedaEquiv.symm
      ((rightMappingSpaceVertexEquiv (diagramVertex E) (diagramVertex E)).symm
        (Edge.id (diagramVertex E))) ≫ rightTransformationsToEnd E E

theorem endIdentityInFiber_inclusion :
    endIdentityInFiber E ≫ (endOverDiagramsFiberIso E E).inv ≫ pullback.fst _ _ =
      endOverDiagramsIdentity E := by
  exact (Category.assoc _ _ _).symm

private theorem twistedMap_projection (d : K ⟶ C) :
    twistedMap d ≫ twistedArrowProjection C = twistedArrowProjection K ≫ endBaseMap d d := by
  rw [twistedArrowProjection_endBaseMap]
  apply prod.hom_ext
  · simp only [Category.assoc, twistedArrowProjection_fst, prod.lift_fst]
    apply SSet.hom_ext
    intro n
    exact (d.naturality (AugmentedSimplexCategory.inl' n.unop n.unop).op).symm
  · simp only [Category.assoc, twistedArrowProjection_snd, prod.lift_snd]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.opObjEquiv.symm (C.map (AugmentedSimplexCategory.inr' n.unop n.unop).op
      (d.app _ x)) = SSet.opObjEquiv.symm (d.app _ (K.map
        (AugmentedSimplexCategory.inr' n.unop n.unop).op x))
    exact congrArg SSet.opObjEquiv.symm (d.naturality_apply _ x).symm

/-- The morphism of the original slice induced by edgewise subdivision of
the fixed diagram. -/
def endIdentitySliceMap : endSourceFibration K ⟶ endTargetFibration E E :=
  Over.homMk (pullback.lift (twistedMap E) (twistedArrowProjection K)
    (twistedMap_projection E)) (pullback.lift_snd _ _ _)

theorem endIdentitySliceMap_fst_app (n : SimplexCategoryᵒᵖ) (s : (twistedArrow K).obj n) :
    ((endIdentitySliceMap E).left ≫ pullback.fst (twistedArrowProjection C) (endBaseMap E E)).app
      n s = E.app (twistedArrowOrdinal.op.obj n) s :=
  congrArg (fun (f : twistedArrow K ⟶ twistedArrow C) ↦ f.app n s) (pullback.lift_fst _ _ _)

private theorem twistedArrow_const_identity {X T : SSet.{u}} (a : X _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (t : T.obj n) :
    (SSet.const (Y := twistedArrow X) (Edge.id a).edge : T ⟶ twistedArrow X).app n t =
      X.map (SimplexCategory.const (twistedArrowOrdinal.obj n.unop) ⦋0⦌ 0).op a := by
  change X.map (twistedArrowOrdinal.map (SimplexCategory.const n.unop ⦋0⦌ 0)).op
    (X.map (SimplexCategory.σ (0 : Fin 1)).op a) = _
  have h : (SimplexCategory.σ (0 : Fin 1)).op ≫
      (twistedArrowOrdinal.map (SimplexCategory.const n.unop ⦋0⦌ 0)).op =
        (SimplexCategory.const (twistedArrowOrdinal.obj n.unop) ⦋0⦌ 0).op := by
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.isTerminalZero.hom_ext
  rw [← h, Functor.map_comp]
  rfl

private theorem endIdentityInFiber_family :
    (sectionSpaceHomEquiv (twistedArrowProjection C)
      (prod.lift (twistedArrowSource K ≫ E) (twistedArrowTarget K ≫ opFunctor.map E)) _
      (endIdentityInFiber E)).val = fst _ _ ≫ twistedMap E := by
  let i : (Δ[0] : SSet.{u}) ⟶ RightTransformations E E :=
    SSet.yonedaEquiv.symm
      ((rightMappingSpaceVertexEquiv (diagramVertex E) (diagramVertex E)).symm
        (Edge.id (diagramVertex E)))
  have hi : i ≫ transformationArrows E E =
      SSet.const (Y := twistedArrow ((ihom K).obj C)) (Edge.id (diagramVertex E)).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change ((twistedArrowFiberInclusion (diagramVertex E) (diagramVertex E)).app (op ⦋0⦌))
      ((rightMappingSpaceToTwistedArrowFiber _ _).app (op ⦋0⦌) (SSet.yonedaEquiv i)) = _
    dsimp only [i]
    rw [rightMappingSpaceToTwistedArrowFiber_vertex, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  change (sectionSpaceHomEquiv _ _ _ (i ≫ rightTransformationsToEnd E E)).val = _
  rw [rightTransformationEndFamily_of_test]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  change ((ihom.ev K).app C).app (twistedArrowOrdinal.op.obj n)
    (s.1, (i ≫ transformationArrows E E).app n s.2) = E.app _ s.1
  rw [hi, twistedArrow_const_identity]
  let t : (Δ[0] : SSet.{u}).obj (twistedArrowOrdinal.op.obj n) :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  exact evaluation_constant_diagram_app E _ s.1 t

/-- The original identity section is the actual slice map induced by `E`,
including its action on every simplex of the twisted-arrow index. -/
theorem endIdentityInFiber_to_slice :
    (endSliceMappingIso E E).hom.app (op ⦋0⦌) (SSet.yonedaEquiv (endIdentityInFiber E)) =
      sliceZeroHomEquiv (endSourceFibration K) (endTargetFibration E E)
        (endIdentitySliceMap E) := by
  rw [endSliceMappingIso_hom_app, Equiv.symm_apply_apply]
  apply Subtype.ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
      (fst (twistedArrow K) Δ[0] ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
    simp only [pullback.lift_fst, Category.assoc]
    exact endIdentityInFiber_family E
  · change pullback.lift _ _ _ ≫ pullback.snd _ _ =
      (fst (twistedArrow K) Δ[0] ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
    simp only [pullback.lift_snd, Category.assoc]
    rfl

section SliceMapping

variable {S : SSet.{u}} {A B P Q : Over S}

private def sliceMappingWhisker (a : A ⟶ B) (b : P ⟶ Q) :
    sliceEnrichedMapping B P ⟶ sliceEnrichedMapping A Q where
  app d := ↾fun m ↦ ⟨(a.left ▷ stdSimplex.obj d.unop) ≫ m.val ≫ b.left, by
    rw [Category.assoc, Category.assoc, Over.w, m.property, whiskerRight_fst_assoc, Over.w]⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    change _ ◁ stdSimplex.map f.unop ≫ (a.left ▷ _) ≫ t.val ≫ b.left =
      (a.left ▷ _) ≫ (_ ◁ stdSimplex.map f.unop ≫ t.val) ≫ b.left
    rw [Category.assoc, ← whisker_exchange_assoc]

private theorem sliceMappingWhisker_id (A P : Over S) :
    sliceMappingWhisker (𝟙 A) (𝟙 P) = 𝟙 (sliceEnrichedMapping A P) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro m
  apply Subtype.ext
  change (𝟙 A.left ▷ stdSimplex.obj d.unop) ≫ m.val ≫ 𝟙 P.left = m.val
  simp

private theorem sliceMappingWhisker_comp {D R : Over S} (a : A ⟶ B) (a' : D ⟶ A)
    (b : P ⟶ Q) (b' : Q ⟶ R) :
    sliceMappingWhisker a b ≫ sliceMappingWhisker a' b' =
      sliceMappingWhisker (a' ≫ a) (b ≫ b') := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro m
  apply Subtype.ext
  change (a'.left ▷ stdSimplex.obj d.unop) ≫ ((a.left ▷ _) ≫ m.val ≫ b.left) ≫ b'.left =
    ((a' ≫ a).left ▷ _) ≫ m.val ≫ (b ≫ b').left
  simp only [Over.comp_left, comp_whiskerRight, Category.assoc]

private def sliceMappingCylinder {T : SSet.{u}} (a : T ⟶ sliceEnrichedMapping A B)
    (b : T ⟶ sliceEnrichedMapping P Q) : sliceEnrichedMapping B P ⊗ T ⟶
      sliceEnrichedMapping A Q :=
  lift (lift (snd _ _ ≫ a) (fst _ _) ≫ eComp SSet.{u} A B P) (snd _ _ ≫ b) ≫ eComp SSet.{u} A P Q

private theorem sliceMappingCylinder_endpoint (i : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (a : (sliceSimplicialTensor S Δ[1]).obj A ⟶ B)
    (b : (sliceSimplicialTensor S Δ[1]).obj P ⟶ Q)
    (a₀ : A ⟶ B) (b₀ : P ⟶ Q)
    (ha : lift (𝟙 A.left) (SSet.const (SSet.yonedaEquiv i)) ≫ a.left = a₀.left)
    (hb : lift (𝟙 P.left) (SSet.const (SSet.yonedaEquiv i)) ≫ b.left = b₀.left) :
    lift (𝟙 _) (SSet.const (SSet.yonedaEquiv i)) ≫
      sliceMappingCylinder ((sliceSimplicialMappingHomEquiv A B Δ[1]).symm a)
        ((sliceSimplicialMappingHomEquiv P Q Δ[1]).symm b) =
      sliceMappingWhisker a₀ b₀ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro m
  apply Subtype.ext
  let t : (Δ[1] : SSet.{u}).obj d := (SSet.const (SSet.yonedaEquiv i) :
    sliceEnrichedMapping B P ⟶ Δ[1]).app d m
  have ht : SSet.yonedaEquiv.symm t = (SSet.const (SSet.yonedaEquiv i) :
      stdSimplex.obj d.unop ⟶ Δ[1]) := by
    apply SSet.yonedaEquiv.injective
    rfl
  have h (X Y : Over S) (k : (sliceSimplicialTensor S Δ[1]).obj X ⟶ Y)
      (k₀ : X ⟶ Y) (hk : lift (𝟙 X.left) (SSet.const (SSet.yonedaEquiv i)) ≫
        k.left = k₀.left) :
      (((sliceSimplicialMappingHomEquiv X Y Δ[1]).symm k).app d t).val =
        fst _ _ ≫ k₀.left := by
    rw [sliceSimplicialMappingHomEquiv_symm_app, ht, ← hk]
    rw [← Category.assoc]
    refine congrArg (· ≫ k.left) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  change lift (lift (((sliceSimplicialMappingHomEquiv A B Δ[1]).symm a).app d t).val
      (snd _ _) ≫ m.val) (snd _ _) ≫
      (((sliceSimplicialMappingHomEquiv P Q Δ[1]).symm b).app d t).val =
    (a₀.left ▷ stdSimplex.obj d.unop) ≫ m.val ≫ b₀.left
  rw [h A B a a₀ ha, h P Q b b₀ hb]
  rw [lift_fst_assoc]
  have hpre : lift (fst _ (stdSimplex.obj d.unop) ≫ a₀.left) (snd _ _) =
      a₀.left ▷ stdSimplex.obj d.unop := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hpre, Category.assoc]

private theorem sliceMappingWhisker_homotopy {a a' : A ⟶ B} {b b' : P ⟶ Q}
    (ha : SimplicialHomotopicOver a a') (hb : SimplicialHomotopicOver b b') :
    Nonempty (SSet.Homotopy (sliceMappingWhisker a b) (sliceMappingWhisker a' b')) := by
  obtain ⟨H, hH⟩ := ha
  obtain ⟨J, hJ⟩ := hb
  let f : (sliceSimplicialTensor S Δ[1]).obj A ⟶ B := Over.homMk H.h hH
  let g : (sliceSimplicialTensor S Δ[1]).obj P ⟶ Q := Over.homMk J.h hJ
  refine ⟨simplicialHomotopyOfCylinder
    (sliceMappingCylinder ((sliceSimplicialMappingHomEquiv A B Δ[1]).symm f)
      ((sliceSimplicialMappingHomEquiv P Q Δ[1]).symm g)) ?_ ?_⟩
  · exact sliceMappingCylinder_endpoint (stdSimplex.δ 1) f g a b H.h₀ J.h₀
  · exact sliceMappingCylinder_endpoint (stdSimplex.δ 0) f g a' b' H.h₁ J.h₁

private theorem sliceMappingWhisker_inverse (a : A ⟶ B) (b : P ⟶ Q)
    (ha : HasSimplicialHomotopyInverseOver a) (hb : HasSimplicialHomotopyInverseOver b) :
    HasSimplicialHomotopyInverse (sliceMappingWhisker a b) := by
  obtain ⟨a', ha₁, ha₂⟩ := ha
  obtain ⟨b', hb₁, hb₂⟩ := hb
  refine ⟨sliceMappingWhisker a' b', ?_, ?_⟩
  · rw [sliceMappingWhisker_comp, ← sliceMappingWhisker_id]
    exact sliceMappingWhisker_homotopy ha₂ hb₁
  · rw [sliceMappingWhisker_comp, ← sliceMappingWhisker_id]
    exact sliceMappingWhisker_homotopy ha₁ hb₂

end SliceMapping

section Straightening

local notation "S" => K ⨯ K.op

/-- Models of the two original right fibrations over the same base. The
directions of the comparison maps allow composition in the enriched Hom. -/
structure EndStraightening where
  source : ProjectivelyBifibrantCoherentDiagrams S
  target : ProjectivelyBifibrantCoherentDiagrams S
  fromOriginal : endSourceFibration K ⟶ ((coherentUnstraighteningRightFibrationFunctor S).obj source).val
  toOriginal : ((coherentUnstraighteningRightFibrationFunctor S).obj target).val ⟶ endTargetFibration Z E
  fromOriginal_equivalence : HasSimplicialHomotopyInverseOver fromOriginal
  toOriginal_equivalence : HasSimplicialHomotopyInverseOver toOriginal

/-- Apply the exact unstraightening Hom map and the two comparisons over
the original base, then undo the simplicial identification of the end. -/
def EndStraightening.toEnd {Z E : K ⟶ C} (d : EndStraightening Z E) :
    SimplicialPresheaf.enrichedMapping d.source.val.presheaf d.target.val.presheaf ⟶
      comparisonEnd Z E :=
  (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map
      d.source.val d.target.val ≫
    sliceMappingWhisker d.fromOriginal d.toOriginal ≫ (endSliceMappingIso Z E).inv

theorem EndStraightening.toEnd_weakEquivalence {Z E : K ⟶ C} (d : EndStraightening Z E) :
    simplicialGeometricWeakEquivalences d.toEnd := by
  rw [EndStraightening.toEnd]
  apply simplicialGeometricWeakEquivalences.comp_mem _ _
  · exact coherentUnstraighteningEnrichedFunctor_map_weakEquivalence
      d.source.val d.target.val d.source.property.1 d.source.property.2 d.target.property.2
  · exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (sliceMappingWhisker_inverse _ _ d.fromOriginal_equivalence d.toOriginal_equivalence))
      (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The Hom comparison is a simplicial homotopy equivalence of the actual
mapping complexes. -/
theorem EndStraightening.toEnd_inverse [C.Quasicategory] (d : EndStraightening Z E) :
    HasSimplicialHomotopyInverse d.toEnd := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let := SimplicialPresheafDiagram.projectiveModelCategory (coherentRealization.obj S)
  let : IsFibrant d.target.val := projective_isFibrant _ d.target.property.2
  let : (SimplicialPresheaf.enrichedMapping d.source.val.presheaf d.target.val.presheaf).KanComplex :=
    IsQuillenAdjunction.isFibrant_obj
      (SimplicialPresheafDiagram.isQuillenAdjunction_tensorHom d.source.val d.source.property.1)
      d.target.val
  let : (comparisonEnd Z E).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_twistedArrowProjection C) _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      d.toEnd_weakEquivalence)

/-- The exact correspondence applies simultaneously to the original
twisted projection and the pullback along the two supplied diagrams. -/
theorem exists_endStraightening [K.Quasicategory] [C.Quasicategory] :
    Nonempty (EndStraightening Z E) := by
  obtain ⟨F, a, hF, hFKan, a', ha, ha'⟩ :=
    (coherentUnstraightening_rightFibration_equivalence S).2.2
      (endSourceFibration K) (rightFibrations_endSource (K := K))
  obtain ⟨G, b, hG, hGKan, hb⟩ :=
    (coherentUnstraightening_rightFibration_equivalence S).2.2
      (endTargetFibration Z E) (rightFibrations_endTarget Z E)
  exact ⟨⟨⟨F, hF, hFKan⟩, ⟨G, hG, hGKan⟩, a', b, ⟨a, ha', ha⟩, hb⟩⟩

private theorem sliceMappingWhisker_zeroHom {W : SSet.{u}} {A B P Q : Over W}
    (a : A ⟶ B) (b : P ⟶ Q) (f : B ⟶ P) :
    (sliceMappingWhisker a b).app (op ⦋0⦌) (sliceZeroHomEquiv B P f) =
      sliceZeroHomEquiv A Q (a ≫ f ≫ b) := by
  apply Subtype.ext
  change (a.left ▷ Δ[0]) ≫ (fst _ _ ≫ f.left) ≫ b.left =
    fst _ _ ≫ (a.left ≫ f.left ≫ b.left)
  simp only [Category.assoc, whiskerRight_fst_assoc]

/-- At the chosen identity the comparison on a straightened transformation
is precisely the equation of maps in the original slice. -/
theorem EndStraightening.toEnd_identity_iff (d : EndStraightening E E)
    (s : (Δ[0] : SSet.{u}) ⟶
      SimplicialPresheaf.enrichedMapping d.source.val.presheaf d.target.val.presheaf) :
    s ≫ d.toEnd = endIdentityInFiber E ↔
      d.fromOriginal ≫ (sliceZeroHomEquiv _ _).symm
        (SSet.yonedaEquiv (s ≫
          (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map
            d.source.val d.target.val)) ≫ d.toOriginal = endIdentitySliceMap E := by
  rw [← CategoryTheory.cancel_mono (endSliceMappingIso E E).hom]
  simp only [EndStraightening.toEnd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← SSet.yonedaEquiv.injective.eq_iff]
  have hi : SSet.yonedaEquiv (endIdentityInFiber E ≫ (endSliceMappingIso E E).hom) =
      sliceZeroHomEquiv _ _ (endIdentitySliceMap E) :=
    (SSet.yonedaEquiv_comp _ _).trans (endIdentityInFiber_to_slice E)
  let f := (sliceZeroHomEquiv _ _).symm
      (SSet.yonedaEquiv (s ≫
        (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map
          d.source.val d.target.val))
  have hf : sliceZeroHomEquiv _ _ f = SSet.yonedaEquiv (s ≫
      (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map
        d.source.val d.target.val) := Equiv.apply_symm_apply _ _
  change SSet.yonedaEquiv (s ≫ _ ≫ _) = SSet.yonedaEquiv
    (endIdentityInFiber E ≫ (endSliceMappingIso E E).hom) ↔ _
  rw [hi, ← Category.assoc s, SSet.yonedaEquiv_comp, ← hf]
  have hw := sliceMappingWhisker_zeroHom d.fromOriginal d.toOriginal f
  exact (Iff.intro (fun h ↦ hw.symm.trans h) (fun h ↦ hw.trans h)).trans
    (sliceZeroHomEquiv _ _).injective.eq_iff

/-- The chosen identity has a preimage up to simplicial homotopy through
the same Hom comparison. -/
theorem EndStraightening.exists_identity_preimage [C.Quasicategory] (d : EndStraightening E E) :
    ∃ s : (Δ[0] : SSet.{u}) ⟶
        SimplicialPresheaf.enrichedMapping d.source.val.presheaf d.target.val.presheaf,
      Nonempty (SSet.Homotopy (s ≫ d.toEnd) (endIdentityInFiber E)) := by
  obtain ⟨r, _, ⟨H⟩⟩ := d.toEnd_inverse
  refine ⟨endIdentityInFiber E ≫ r, ⟨simplicialHomotopyOfCylinder
    ((endIdentityInFiber E ▷ Δ[1]) ≫ H.h) ?_ ?_⟩⟩
  · rw [SSet.ι₀_comp_assoc, H.h₀, ← Category.assoc]
  · rw [SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]

set_option maxHeartbeats 600000 in
/-- A simplicial comparison into the straightened mapping object suffices
if its composite is homotopic to the original transformation-to-end map.
The weak equivalence condition is equivalent on these two maps. -/
theorem EndStraightening.originalComparison_iff [C.Quasicategory]
    (d : EndStraightening Z E)
    (f : RightTransformations Z E ⟶
      SimplicialPresheaf.enrichedMapping d.source.val.presheaf d.target.val.presheaf)
    (h : Nonempty (SSet.Homotopy (f ≫ d.toEnd) (rightTransformationsToEnd Z E))) :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) ↔
      simplicialGeometricWeakEquivalences f := by
  let : (RightTransformations Z E).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (diagramVertex Z) (diagramVertex E)
  let : (comparisonEnd Z E).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_twistedArrowProjection C) _
  let X : KanHomotopyCategory.{u} := ⟨RightTransformations Z E, inferInstance⟩
  let Y : KanHomotopyCategory.{u} := ⟨comparisonEnd Z E, inferInstance⟩
  have hClass : KanHomotopyCategory.classOf (X := X) (Y := Y) (f ≫ d.toEnd) =
      KanHomotopyCategory.classOf (X := X) (Y := Y) (rightTransformationsToEnd Z E) :=
    (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 h
  have geometric_iff (g : RightTransformations Z E ⟶ comparisonEnd Z E) :
      simplicialGeometricWeakEquivalences g ↔
        IsIso (KanHomotopyCategory.classOf (X := X) (Y := Y) g) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).trans
        (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) _).symm)
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := X) (Y := Y), ← hClass, ← geometric_iff]
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    Functor.map_comp, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  let : IsIso (toKanHomotopyCategory.map d.toEnd) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      d.toEnd_weakEquivalence
  exact isIso_comp_right_iff _ _

/-- Finality at the specified identity is equivalent to the GHN comparison
being a weak equivalence through the enriched Hom of the straightened
diagrams, with the composite compared on the original end. -/
theorem endOverDiagrams_isFinal_iff_straightenedComparison [K.Quasicategory] [C.Quasicategory] :
    IsFinal (endOverDiagrams E) (SSet.yonedaEquiv (endOverDiagramsIdentity E)) ↔
      ∀ Z : K ⟶ C, ∃ (d : EndStraightening Z E)
        (f : RightTransformations Z E ⟶
          SimplicialPresheaf.enrichedMapping d.source.val.presheaf d.target.val.presheaf),
          simplicialGeometricWeakEquivalences f ∧
            Nonempty (SSet.Homotopy (f ≫ d.toEnd) (rightTransformationsToEnd Z E)) := by
  rw [endOverDiagrams_isFinal_iff]
  constructor
  · intro h Z
    obtain ⟨d⟩ := exists_endStraightening Z E
    obtain ⟨r, _, ⟨H⟩⟩ := d.toEnd_inverse
    let f := rightTransformationsToEnd Z E ≫ r
    have hf : Nonempty (SSet.Homotopy (f ≫ d.toEnd) (rightTransformationsToEnd Z E)) := by
      refine ⟨simplicialHomotopyOfCylinder
        ((rightTransformationsToEnd Z E ▷ Δ[1]) ≫ H.h) ?_ ?_⟩
      · rw [SSet.ι₀_comp_assoc, H.h₀, ← Category.assoc]
      · rw [SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]
    exact ⟨d, f, (d.originalComparison_iff Z E f hf).1 (h Z), hf⟩
  · intro h Z
    obtain ⟨d, f, he, hf⟩ := h Z
    exact (d.originalComparison_iff Z E f hf).2 he

end Straightening

end

end HigherToposTheory.WeakExponentialLimit

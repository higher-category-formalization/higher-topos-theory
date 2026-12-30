module

public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter2.HFinalInvariance

/-!
# The actual graph as a family of section pairs

The graph of every map from K to L gives a section of the same coefficient
in the strict slice over K. The resulting map to section pairs is an
equivalence. The classifying property of the slice over L therefore tests
families of inverse images by their two coordinates together.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pointedSectionPair_equivalence {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {φ : spaces.{u} ⟶ Z} (hφ : IsInverseImageFunctor φ) (L : spaces.{u} _⦋0⦌)
    {x : Z _⦋0⦌} (hx : IsFinal Z x) :
    ∃ d : cylinderMappingFiber x (φ.app (op ⦋0⦌) L) ⟶ sectionPairs L Z,
      categoricalEquivalences d ∧
      d ≫ pullback.fst _ _ ≫ (pointedObjects Z).ι = pullback.fst _ _ ∧
      d ≫ pullback.snd _ _ = SSet.const (inverseImageVertex hφ) := by
  let : Z.Quasicategory := hZ.quasicategory
  let X : SSet.{u + 1} := inverseImageFunctors spaces.{u} Z
  let p := pointedObjectsTarget Z
  let r := inverseImageEvaluation L Z
  let q := pullback.snd p r
  let b : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const (inverseImageVertex hφ)
  have ht : trivialKanFibrations (terminal.from X) :=
    hZ.trivialKanFibrations_terminal_from_inverseImageFunctors_spaces
  let : X.KanComplex := (isLeftFibration_terminal_iff_kanComplex X).1
    (isLeftFibration_of_fibration (fibration_of_trivialKanFibrations ht))
  have hb : categoricalEquivalences b := by
    apply categoricalEquivalences.of_postcomp b (terminal.from X)
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ ht))
    let : IsIso (b ≫ terminal.from X) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  have hq := (isRightFibration_of_fibration
    (fibration_of_isLeftFibration_of_kanComplex q (isLeftFibration_sectionPairs_snd hZ L))).isCartesianFibration
  have hF := (hq.isCategoricalEquivalence_pullback_fst
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hb)).categoricalEquivalences
  obtain ⟨c, hc, hc₀⟩ := exists_mappingSpace_equivalence_pointedObjectsTarget_fiber hx (φ.app (op ⦋0⦌) L)
  have he : b ≫ r = SSet.const (φ.app (op ⦋0⦌) L) := by
    unfold b r
    rw [SSet.const_comp, inverseImageEvaluation_app_inverseImageVertex]
  let e := pullbackLeftPullbackSndIso p r b ≪≫ pullback.congrHom (rfl : p = p) he
  refine ⟨c ≫ e.inv ≫ pullback.fst q b, categoricalEquivalences.comp_mem _ _ hc
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hF), ?_, ?_⟩
  · have h : e.inv ≫ pullback.fst q b ≫ pullback.fst p r =
        pullback.fst p (SSet.const (φ.app (op ⦋0⦌) L) : (Δ[0] : SSet.{u + 1}) ⟶ Z) := by
      unfold e
      rw [Iso.inv_comp_eq,
        Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
        pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
    rw [Category.assoc, Category.assoc]
    refine Eq.trans (congrArg (c ≫ ·) ((reassoc_of% h) (pointedObjects Z).ι)) ?_
    exact hc₀
  · rw [Category.assoc, Category.assoc, pullback.condition]
    simp only [b, SSet.comp_const]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact graph in the strict slice, together with the inverse image from
the same Cartesian cylinder, gives an equivalence to the category of section
pairs. Any family of inverse images classifying this pair diagram is an
equivalence on the entire mapping space. -/
theorem exists_actualSliceFixedPair_sectionPair_equivalence (K L : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let a := arrowEndpoint C 0
    let r := lift a p
    let T := cylinderMappingFiber K L
    let m : T ⟶ E := pullback.fst _ _
    let F := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ C)
    let i : F ⟶ E := pullback.fst _ _
    ∀ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E)
      (hj : j ≫ a = 𝟙 C)
      (_hJ : j ≫ p = SSet.const (spaces.ofKan onePointSpace.{u}))
      (_hEnd : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd C C ≫ j))
      (hl : l ≫ (ihom (C ⊗ C)).map p = SliceClassification.swapFamily (fst C C ≫ j))
      (_hCL : HigherToposTheory.IsCartesianEdge ((ihom (C ⊗ C)).map p) l)
      (t : (Δ[2] : SSet.{u + 1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 0 ≫ t = l ≫ (pre r).app E →
      stdSimplex.δ 2 ≫ t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      SSet.ι₀ ≫ uncurry (stdSimplex.δ 2 ≫ t) = a ≫ curry (snd I C) →
      (stdSimplex.δ 1 ≫ t) ≫ (ihom E).map a = SliceClassification.swapFamily (𝟙 E) →
      let φ := actualSliceCoefficientFiberFunctor j l hl K 0 ≫
        (pullback.congrHom rfl (actualSliceCoefficientBaseEdge_zero_of_source j hj K)).hom
      ∃ (hφ : IsInverseImageFunctor φ) (x : F _⦋0⦌) (g : T ⟶ cylinderMappingFiber x (φ.app _ L))
        (d : T ⟶ sectionPairs L F),
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ F) ≫ i = SSet.const K ≫ curry (snd I C) ∧
        cylinderFamilyPrism g ≫ i = (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        d ≫ pullback.fst _ _ ≫ (pointedObjects F).ι = g ≫ pullback.fst _ _ ∧
        d ≫ pullback.snd _ _ = SSet.const (inverseImageVertex hφ) ∧
        HasSimplicialHomotopyInverse g ∧ categoricalEquivalences d ∧
        ∀ f : T ⟶ (inverseImageFunctors (spaceSliceTopos L) F : SSet.{u + 1}),
          AreHomotopic (f ≫ sectionComparison (.of_geometricMorphism (spaceSliceMorphism L))
            (actualSliceCanonicalUnitEdge L) (isFinal_overcategoryVertex_id L) F) d →
          categoricalEquivalences f := by
  intro C I E p a r T m F i j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput φ
  let k : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
  let q := overcategoryToFixedTargetArrowFiber k
  have hF := isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K
  let : F.Quasicategory := hF.quasicategory
  let : (simplicialOvercategory k).Quasicategory := quasicategory_simplicialOvercategory k
  obtain ⟨x, g, hx, hg, hEq⟩ := exists_actualSliceFixedPair_mappingFiber_equivalence K L
    j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput
  have hxF : IsFinal F x := by
    rw [← overcategoryToFixedTargetArrowFiber_identity K x hx]
    exact (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        (.of_categoricalEquivalences _ (categoricalEquivalences_overcategoryToFixedTargetArrowFiber k))
        (overcategoryVertex (Edge.id K))).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_overcategoryVertex_id K)))
  have hφ : IsInverseImageFunctor φ := by
    have cast {z z' : (Δ[0] : SSet.{u + 1}) ⟶ C} (h : z = z')
        (G : C ⟶ fixedTargetArrowFiber z) (hG : IsInverseImageFunctor G) :
        IsInverseImageFunctor (G ≫ (pullback.congrHom (rfl : p = p) h).hom) := by
      subst z'
      have hr : (pullback.congrHom (rfl : p = p) (rfl : z = z)).hom = 𝟙 _ := by simp
      rw [hr, Category.comp_id]
      exact hG
    exact cast _ _ (isInverseImageFunctor_actualSliceCoefficientFiberFunctor j l hj hJ hEnd hl hCL K)
  obtain ⟨v, hv, hv₀, hv₁⟩ := exists_pointedSectionPair_equivalence hF hφ L hxF
  let : T.KanComplex := cylinderMappingFiber_kanComplex K L
  let : (cylinderMappingFiber x (φ.app _ L)).KanComplex := cylinderMappingFiber_kanComplex _ _
  have hG : categoricalEquivalences g :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hEq
  have hd := categoricalEquivalences.comp_mem _ _ hG hv
  refine ⟨hφ, x, g, g ≫ v, hx, hg, by rw [Category.assoc, hv₀],
    by rw [Category.assoc, hv₁, SSet.comp_const], hEq, hd, ?_⟩
  intro f hf
  let : (spaceSliceTopos L).Quasicategory := (isInfinityTopos_spaceSliceTopos L).quasicategory
  let : (sectionPairs L F).Quasicategory := quasicategory_sectionPairs hF L
  have hComp := categoricalEquivalences_sectionComparison_slice isInfinityTopos_spaces
    (spaceSliceMorphism L) (spaceSliceUnit L) (spaceSliceUnit_isUnit L)
    (actualSliceCanonicalUnitEdge L) rfl (isFinal_overcategoryVertex_id L) hF
  exact categoricalEquivalences.of_postcomp _ _ hComp
    (categoricalEquivalences_of_areHomotopic hf.symm hd)

end
end HigherToposTheory.ToposShape

module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.ModelCategory.Over

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The contravariant and Kan–Quillen slice models

[HTT Proposition 3.1.5.7, printed p. 168](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=186).
The identity on `Over S` is left Quillen from the printed contravariant model to
the Kan–Quillen slice. Over a Kan complex the two models have the same classes,
and this identity adjunction is a Quillen equivalence.

We use Mathlib's Kan–Quillen cofibrations and fibrations, the geometric
weak equivalences, and Mathlib's model category construction on slices.
For the reverse comparison, take a right anodyne replacement of the target
over the base and factor the composite in the contravariant model. The second
factor is then a right fibration over a Kan complex, by the dual of HTT Lemma
2.1.3.3. The printed proof cites Lemma 2.1.3.4 at this step.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

open scoped SSet.modelCategoryQuillen in
-- The pinned Mathlib supplies the two generating families and the slice construction.
@[instance_reducible] private def kanQuillenModel : ModelCategory SSet.{u} := by
  letI : CategoryWithWeakEquivalences SSet.{u} := ⟨simplicialGeometricWeakEquivalences⟩
  have : (weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty :=
    inferInstanceAs simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
  have hC : cofibrations SSet.{u} = monomorphisms _ := modelCategoryQuillen.cofibrations_eq
  have hF : fibrations SSet.{u} = modelCategoryQuillen.J.rlp := modelCategoryQuillen.fibrations_eq
  have hTC : trivialCofibrations SSet.{u} = anodyneExtensions := by
    rw [trivialCofibrations, hC]
    ext X Y f
    exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).symm
  have hTF : trivialFibrations SSet.{u} = trivialKanFibrations := by
    change trivialFibrations SSet.{u} = modelCategoryQuillen.I.rlp
    rw [← rlp_monomorphisms]
    ext X Y f
    rw [mem_trivialFibrations_iff, weakEquivalence_iff]
    refine ⟨fun ⟨hf, hw⟩ ↦ by
      let := hf
      exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2 hw,
      fun hp ↦ ?_⟩
    let : Fibration f := (modelCategoryQuillen.fibration_iff f).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ hp)
    exact ⟨inferInstance,
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 hp⟩
  letI : IsWeakFactorizationSystem (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) := by
    rw [hTC, hF, anodyneExtensions_eq_llp_rlp]
    exact ⟨rlp_llp_rlp _, rfl, inferInstance⟩
  letI : IsWeakFactorizationSystem (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) := by
    rw [hC, hTF]
    exact ⟨rlp_monomorphisms, trivialKanFibrations_llp_eq_monomorphisms, inferInstance⟩
  exact ModelCategory.mk' _

/-- The canonical Mathlib slice of the Kan–Quillen model structure. -/
@[instance_reducible] def kanQuillenSliceModel (S : SSet.{u}) : ModelCategory (Over S) :=
  @ModelCategory.over SSet.{u} _ S kanQuillenModel

/-- Kan–Quillen slice cofibrations are the printed contravariant cofibrations, for any base. -/
theorem kanQuillenSlice_cofibrations (S : SSet.{u}) :
    @cofibrations (Over S) _ (kanQuillenSliceModel S).categoryWithCofibrations =
      contravariantCofibrations S := by
  ext X Y f
  exact (contravariantCofibrations_iff f).symm

/-- Kan–Quillen slice weak equivalences are geometric weak equivalences on total spaces. -/
theorem kanQuillenSlice_weakEquivalences (S : SSet.{u}) :
    @weakEquivalences (Over S) _ (kanQuillenSliceModel S).categoryWithWeakEquivalences =
      MorphismProperty.over simplicialGeometricWeakEquivalences := by
  unfold kanQuillenSliceModel
  rfl

/-- Kan–Quillen slice fibrations are Kan fibrations on total spaces. -/
theorem kanQuillenSlice_fibrations (S : SSet.{u}) :
    @fibrations (Over S) _ (kanQuillenSliceModel S).categoryWithFibrations =
      MorphismProperty.over modelCategoryQuillen.J.rlp := by
  unfold kanQuillenSliceModel
  rfl

/-- For any simplicial base, a contravariant equivalence is a geometric weak equivalence
on total spaces. -/
theorem simplicialGeometricWeakEquivalences_of_contravariantHEquivalences
    {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) (hf : contravariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences f.left := by
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff f.left).1
  let g := (overOpFunctor S).map f
  let K := factorizationData leftAnodyneExtensions leftFibrations ((overOpFunctor S).obj Y).hom
  let j : (overOpFunctor S).obj Y ⟶ Over.mk K.p := Over.homMk K.i K.fac
  have hj := covariantHEquivalences_of_isLeftAnodyne j
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 K.hi)
  exact simplicialGeometricWeakEquivalences.of_postcomp g.left j.left
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ K.hi))
    (simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration
      (g ≫ j) K.hp (covariantHEquivalences_comp ((contravariantHEquivalences_iff f).1 hf) hj))

private theorem terminal_fibration_of_rightFibrations {S : SSet.{u}} [ModelCategory (Over S)]
    (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    {Z : Over S} (hZ : rightFibrations Z.hom) (t : Z ⟶ Over.mk (𝟙 S)) :
    fibrations (Over S) t := by
  rw [← trivialCofibrations_rlp, trivialCofibrations, hC, hW]
  intro A B i hi
  let : Mono i.left := (contravariantCofibrations_iff i).1 hi.1
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence i hi.2 hZ a
  exact ⟨⟨{ l := l
            fac_left := hl
            fac_right := Over.mkIdTerminal.hom_ext _ _ }⟩⟩

open scoped SSet.modelCategoryQuillen in
private theorem kanComplex_of_rightFibration_over_kan {X S : SSet.{u}} [S.KanComplex]
    (p : X ⟶ S) (hp : IsRightFibration p) : X.KanComplex := by
  let : Fibration p := fibration_of_isRightFibration_of_kanComplex p hp
  exact isFibrant_of_fibration p

open scoped SSet.modelCategoryQuillen in
private theorem rlp_monomorphisms_of_rightFibration_geometric {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] {p : X ⟶ Y} (hp : IsRightFibration p)
    (hw : simplicialGeometricWeakEquivalences p) : (monomorphisms _).rlp p := by
  let : Fibration p := fibration_of_isRightFibration_of_kanComplex p hp
  exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences p hw

private theorem contravariant_of_geometric_of_kanComplex {S : SSet.{u}} [S.KanComplex]
    [ModelCategory (Over S)]
    (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hF : fibrations (Over S) = contravariantHFibrations S)
    {X Y : Over S} (f : X ⟶ Y) (hf : simplicialGeometricWeakEquivalences f.left) :
    weakEquivalences (Over S) f := by
  let K := factorizationData rightAnodyneExtensions rightFibrations Y.hom
  let Z := Over.mk K.p
  let j : Y ⟶ Z := Over.homMk K.i K.fac
  have hj : weakEquivalences (Over S) j := hW.symm ▸
    contravariantHEquivalences_of_isRightAnodyne j
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 K.hi)
  let U := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S)) (f ≫ j)
  let t : Z ⟶ Over.mk (𝟙 S) := Over.homMk K.p (Category.comp_id _)
  have ht := terminal_fibration_of_rightFibrations hC hW K.hp t
  have hpT : fibrations (Over S) (U.p ≫ t) := (fibrations _).comp_mem _ _ U.hp ht
  -- Both the replacement and the intermediate object have Kan total spaces.
  let : Z.left.KanComplex := kanComplex_of_rightFibration_over_kan K.p
    ((isRightFibration_iff_rightFibrations _).2 K.hp)
  let : U.Z.left.KanComplex := kanComplex_of_rightFibration_over_kan U.Z.hom
    (isRightFibration_hom_of_contravariantHFibrations (U.p ≫ t) (hF ▸ hpT))
  have hi : weakEquivalences (Over S) U.i := U.hi.2
  have hp : simplicialGeometricWeakEquivalences U.p.left := by
    apply simplicialGeometricWeakEquivalences.of_precomp U.i.left _
      (simplicialGeometricWeakEquivalences_of_contravariantHEquivalences _ (hW ▸ hi))
    rw [← Over.comp_left, U.fac, Over.comp_left]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences_of_contravariantHEquivalences j (hW ▸ hj))
  have hpW : weakEquivalences (Over S) U.p := hW.symm ▸
    contravariantHEquivalences_of_rlp_monomorphisms U.p
      (rlp_monomorphisms_of_rightFibration_geometric
        (isRightFibration_of_contravariantHFibrations (hF ▸ U.hp)) hp)
  apply (weakEquivalences (Over S)).of_postcomp f j hj
  rw [← U.fac]
  exact (weakEquivalences (Over S)).comp_mem _ _ hi hpW

private theorem contravariantToKanSlice {S : SSet.{u}} {M : ModelCategory (Over S)}
    (hC : letI := M; cofibrations (Over S) = contravariantCofibrations S)
    (hW : letI := M; weakEquivalences (Over S) = contravariantHEquivalences S) :
    @IsQuillenAdjunction (Over S) (Over S) _ _ M (kanQuillenSliceModel S) _ _ Adjunction.id := by
  refine @IsQuillenAdjunction.mk _ _ _ _ M (kanQuillenSliceModel S) _ _ Adjunction.id ?_ ?_
  · intro X Y f hf
    exact (kanQuillenSlice_cofibrations S).symm ▸ (hC ▸ hf)
  · intro X Y f hf
    exact ⟨(kanQuillenSlice_cofibrations S).symm ▸ (hC ▸ hf.1),
      (kanQuillenSlice_weakEquivalences S).symm ▸
        simplicialGeometricWeakEquivalences_of_contravariantHEquivalences f (hW ▸ hf.2)⟩

/-- HTT Proposition 3.1.5.7 for any simplicial base. Both adjoints are the identity on
the original slice. -/
theorem exists_contravariantKanSliceQuillenAdjunction (S : SSet.{u}) :
    ∃ M : ModelCategory (Over S), letI := M
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      @IsQuillenAdjunction (Over S) (Over S) _ _ M (kanQuillenSliceModel S) _ _ Adjunction.id := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
  exact ⟨M, hC, hW, hF, contravariantToKanSlice (M := M) hC hW⟩

/-- HTT Proposition 3.1.5.7 over a Kan base. The two slice models have the same three
classes, and the total derived functors of the identity adjunction are equivalences. -/
theorem exists_contravariantKanSliceQuillenEquivalence (S : SSet.{u}) [S.KanComplex] :
    ∃ (M : ModelCategory (Over S))
      (h : @IsQuillenAdjunction (Over S) (Over S) _ _ M (kanQuillenSliceModel S) _ _ Adjunction.id),
      letI := M
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      cofibrations (Over S) =
        @cofibrations (Over S) _ (kanQuillenSliceModel S).categoryWithCofibrations ∧
      weakEquivalences (Over S) =
        @weakEquivalences (Over S) _ (kanQuillenSliceModel S).categoryWithWeakEquivalences ∧
      fibrations (Over S) =
        @fibrations (Over S) _ (kanQuillenSliceModel S).categoryWithFibrations ∧
      (@IsQuillenAdjunction.leftDerived _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).IsEquivalence ∧
      (@IsQuillenAdjunction.rightDerived _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).IsEquivalence := by
  obtain ⟨M, hC, hW, hF, h⟩ := exists_contravariantKanSliceQuillenAdjunction S
  let := M
  have eqC := hC.trans (kanQuillenSlice_cofibrations S).symm
  have eqW : weakEquivalences (Over S) =
      @weakEquivalences (Over S) _ (kanQuillenSliceModel S).categoryWithWeakEquivalences := by
    rw [kanQuillenSlice_weakEquivalences]
    ext X Y f
    exact ⟨fun hf ↦ simplicialGeometricWeakEquivalences_of_contravariantHEquivalences f (hW ▸ hf),
      contravariant_of_geometric_of_kanComplex hC hW hF f⟩
  have eqTC : trivialCofibrations (Over S) =
      @trivialCofibrations (Over S) _ (kanQuillenSliceModel S).categoryWithCofibrations
        (kanQuillenSliceModel S).categoryWithWeakEquivalences :=
    congrArg₂ (· ⊓ ·) eqC eqW
  have eqF := calc
    fibrations (Over S) = (trivialCofibrations (Over S)).rlp := (trivialCofibrations_rlp _).symm
    _ = _ := congrArg rlp eqTC
    _ = @fibrations (Over S) _ (kanQuillenSliceModel S).categoryWithFibrations := by
      let := kanQuillenSliceModel S
      exact trivialCofibrations_rlp _
  have criterion := @IsQuillenAdjunction.left_isEquivalence_iff_criterion
    _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h
  have hLeft := criterion.2 (by
    intro X Y _ _ f
    rw [weakEquivalence_iff, weakEquivalence_iff]
    rw [eqW]
    have hid : (Adjunction.id.homEquiv X Y).symm f = f := by
      rw [Adjunction.homEquiv_counit]
      simp
    rw [hid])
  have hRight := (@IsQuillenAdjunction.left_isEquivalence_iff_right
    _ _ _ _ M (kanQuillenSliceModel S) _ _ _ h).1 hLeft
  exact ⟨M, h, hC, hW, hF, eqC, eqW, eqF, hLeft, hRight⟩

end HigherToposTheory

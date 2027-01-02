module

public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter4.SmoothCovariantFiberEquivalence
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter5.KappaContinuity
import all HigherToposTheory.Chapter2.CovariantPerfectness
import all HigherToposTheory.Chapter5.SmallFilteredPosets
import LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.SmallFinalSubcomplexes

/-!
# Filtered colimits of Ind-objects

[HTT Definition 5.3.5.1 and Proposition 5.3.5.3, pp. 403–404](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=421).
The right fibration of a presheaf is the opposite of its pointed-spaces
pullback. Its base is the opposite of the lifted opposite of the original
quasicategory. The proof computes in the covariant slice before taking opposites.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open CategoryTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- The actual map from the lifted opposite of `C` to spaces at a presheaf vertex. -/
abbrev printedPresheafMap (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u} :=
  (SSet.functionSpaceVertexEquiv _ _).symm F

/-- Identify the opposite of the lifted opposite base with the lifted original base. -/
def printedPresheafRightFibrationBaseIso (C : SSet.{u}) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op).op ≅ (SSet.uliftFunctor.{u + 1, u}).obj C :=
  (SSet.uliftFunctor.{u + 1, u}).mapIso (SSet.opFunctorCompOpFunctorIso.app C)

/-- The right fibration classified by `F`, obtained by taking the opposite of
its pullback of the pointed-spaces left fibration over the original base. -/
abbrev printedPresheafRightFibration (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    (pullback pointedSpacesProjection (printedPresheafMap C F)).op ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C :=
  SSet.opFunctor.map (pullback.snd pointedSpacesProjection (printedPresheafMap C F)) ≫
    (printedPresheafRightFibrationBaseIso C).hom

/-- The projection of the actual classified total space is a right fibration. -/
theorem rightFibrations_printedPresheafRightFibration (C : SSet.{u})
    (F : (printedPresheaves C) _⦋0⦌) : rightFibrations (printedPresheafRightFibration C F) :=
  rightFibrations.comp_mem _ _ ((leftFibrations_iff_op_rightFibrations _).1
    (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection)) (rightFibrations.of_isIso _)

/-- Comparison over the lifted original base with the literal pullback of the
marked ambient universal right fibration along the opposite presheaf. -/
def printedPresheafRightFibration_ambientIso (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    Over.mk (printedPresheafRightFibration C F) ≅ Over.mk
      (pullback.snd ambientUniversalProjection.hom
        (SSet.opFunctor.map (printedPresheafMap C F) ≫ spacesOppositeToAmbient) ≫
        (printedPresheafRightFibrationBaseIso C).hom) := by
  let b := printedPresheafMap C F
  let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let sq := (IsPullback.of_hasPullback pointedSpacesProjection b).map SSet.opFunctor
  let e : Over.mk (SSet.opFunctor.map (pullback.snd pointedSpacesProjection b)) ≅
      Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) (SSet.opFunctor.map b)) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  exact (Over.map (printedPresheafRightFibrationBaseIso C).hom).mapIso
    (e ≪≫ (ambientUniversalPointedPullbackIso (SSet.opFunctor.map b)).symm)

/-- The actual classified total space is degreewise small in the universe of `C`. -/
theorem printedPresheafRightFibration_degreewiseSmall (C : SSet.{u})
    (F : (printedPresheaves C) _⦋0⦌) :
    FunctorToTypes.Small.{u} (pullback pointedSpacesProjection (printedPresheafMap C F)).op := by
  intro d
  let b := printedPresheafMap C F
  change Small.{u} ((pullback pointedSpacesProjection b).obj _)
  let d' := SimplexCategory.rev.op.obj d
  let : Small.{u} (((SSet.uliftFunctor.{u + 1, u}).obj C.op).obj d') :=
    small_of_injective ULift.down_injective
  let : Small.{u} ((pullback b pointedSpacesProjection).obj d') := small_pointedSpacesPullback_degree b d'
  exact small_of_injective (((pullbackSymmetry pointedSpacesProjection b).app d').toEquiv.injective)

/-- A presheaf is an Ind-object when the total space of its classified right
fibration is `κ`-filtered. -/
abbrev IsIndObject (C : SSet.{u}) (κ : Cardinal.{v}) (F : (printedPresheaves C) _⦋0⦌) : Prop :=
  IsKappaFiltered (pullback pointedSpacesProjection (printedPresheafMap C F)).op κ

/-- HTT Definition 5.3.5.1. The full subcategory of the original presheaf quasicategory
on presheaves whose classified right fibrations have `κ`-filtered total spaces. -/
abbrev indObjects (C : SSet.{u}) (κ : Cardinal.{v}) : (printedPresheaves C).Subcomplex :=
  fullSubcategory (printedPresheaves C) (fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F))

@[simp]
theorem mem_indObjects_obj_zero (C : SSet.{u}) (κ : Cardinal.{v})
    (F : (printedPresheaves C) _⦋0⦌) :
    F ∈ (indObjects C κ).obj (op ⦋0⦌) ↔ IsIndObject C κ F :=
  (mem_fullSubcategory_obj_zero _ _).trans (by rfl)

/- The base-change computations below are adapted from the filtered space
limit preservation proof for Hub #2887 (Book commit 656a67e38d29). -/

private abbrev restrictProjection {E S D : SSet.{u}} (a : E ⟶ S) (d : E ⟶ D) :
    Over D ⥤ Over S :=
  Over.pullback d ⋙ Over.map a

set_option backward.isDefEq.respectTransparency false in
private def restrictProjectionBaseChange {E S D R V : SSet.{u}}
    {a : E ⟶ S} (d : E ⟶ D) {e : R ⟶ E} {t : R ⟶ V} {v : V ⟶ S}
    (h : IsPullback e t a v) :
    Over.pullback (e ≫ d) ⋙ Over.forget R ≅
      restrictProjection a d ⋙ Over.pullback v ⋙ Over.forget V := by
  let B := Over.pullback d
  let P (J : Over D) := (B.obj J).hom
  have square (J : Over D) :
      IsPullback (pullback.fst (P J) e) (pullback.snd (P J) e ≫ t)
        ((restrictProjection a d).obj J).hom v :=
    (IsPullback.of_hasPullback (P J) e).paste_vert h
  let E₁ := Functor.isoWhiskerRight (Over.pullbackComp e d) (Over.forget R)
  refine E₁ ≪≫ ?_
  refine NatIso.ofComponents (fun J ↦ (square J).isoPullback) ?_
  intro J J' f
  apply pullback.hom_ext (f := ((restrictProjection a d).obj J').hom) (g := v)
  · simp only [Functor.comp_map, Over.forget_map, Over.pullback_map_left, Category.assoc,
      IsPullback.isoPullback_hom_fst, pullback.lift_fst]
    dsimp only [P, B]
    rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    rfl
  · simp only [Functor.comp_map, Over.forget_map, Over.pullback_map_left, Category.assoc,
      IsPullback.isoPullback_hom_snd, pullback.lift_snd]
    dsimp only [P, B]
    rw [pullback.lift_snd_assoc]

private def horizontalRow {S D : SSet.{u}} (v : S _⦋0⦌) : D ⟶ S ⊗ D :=
  lift (SSet.const v) (𝟙 D)

private theorem isPullback_horizontalRow {S D : SSet.{u}} (v : S _⦋0⦌) :
    IsPullback (horizontalRow (D := D) v) (stdSimplex.isTerminalObj₀.from D)
      (fst S D) (SSet.const v : Δ[0] ⟶ S) := by
  apply IsPullback.mk' (by simp [horizontalRow, SSet.comp_const])
  · intro Z f g hf _
    simpa [horizontalRow] using congrArg (· ≫ snd S D) hf
  · intro Z f g w
    refine ⟨f ≫ snd S D, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa [horizontalRow, SSet.comp_const] using w.symm
    · simp [horizontalRow]

set_option backward.isDefEq.respectTransparency false in
private theorem isSmooth_restrictProjection {E S D : SSet.{u}} {p : E ⟶ S ⊗ D}
    (hp : leftFibrations p) (J : Over D) :
    IsSmooth ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).obj J).hom := by
  exact isSmooth_productProjectionRestriction hp J

private def verticalColumn {S D : SSet.{u}} (j : (Δ[0] : SSet.{u}) ⟶ D) : S ⟶ S ⊗ D :=
  lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ j)

private theorem isPullback_verticalColumn {E S D : SSet.{u}} (p : E ⟶ S ⊗ D)
    (j : (Δ[0] : SSet.{u}) ⟶ D) :
    IsPullback (pullback.snd j (p ≫ snd S D))
      ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).obj (Over.mk j)).hom
      p (verticalColumn j) := by
  exact isPullback_productProjectionRestriction_column p j

private abbrev rowProjection {E S D : SSet.{u}} (p : E ⟶ S ⊗ D) (v : S _⦋0⦌) :=
  pullback.snd p (horizontalRow v)

private theorem covariantHEquivalences_restrictProjection {E S D : SSet.{u}} [S.Quasicategory]
    {p : E ⟶ S ⊗ D} (hp : leftFibrations p) {J J' : Over D} (f : J ⟶ J')
    (h : ∀ v, simplicialGeometricWeakEquivalences ((Over.pullback (rowProjection p v)).map f).left) :
    covariantHEquivalences S ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).map f) := by
  apply (covariantHEquivalences_iff_geometric_vertexFibers_of_smooth _
    (isSmooth_restrictProjection hp J) (isSmooth_restrictProjection hp J')).2
  intro v
  have square := (IsPullback.of_hasPullback p (horizontalRow v)).paste_vert
    (isPullback_horizontalRow (D := D) v)
  have hrow : pullback.fst p (horizontalRow v) ≫ (p ≫ snd S D) = rowProjection p v := by
    rw [← Category.assoc, pullback.condition]
    simp [horizontalRow, rowProjection]
  let iso := restrictProjectionBaseChange (p ≫ snd S D) square
  let F := Over.pullback (pullback.fst p (horizontalRow v) ≫ p ≫ snd S D) ⋙
    Over.forget (pullback p (horizontalRow v))
  let G := restrictProjection (p ≫ fst S D) (p ≫ snd S D) ⋙
    Over.pullback (SSet.const v : Δ[0] ⟶ S) ⋙ Over.forget Δ[0]
  let e : Arrow.mk (F.map f) ≅ Arrow.mk (G.map f) :=
    Arrow.isoMk (iso.app J) (iso.app J') (iso.hom.naturality f).symm
  apply (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).1
  let pull (r : pullback p (horizontalRow v) ⟶ D) :=
    Over.pullback r ⋙ Over.forget (pullback p (horizontalRow v))
  change simplicialGeometricWeakEquivalences ((pull (pullback.fst p (horizontalRow v) ≫ p ≫ snd S D)).map f)
  rw [hrow]
  exact h v

private abbrev entireShape {D V : SSet.{u}} (j : V ⟶ D) : Over.mk j ⟶ Over.mk (𝟙 D) :=
  Over.homMk j (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_pullback_entireShape_iff {D V R : SSet.{u}} (j : V ⟶ D) (r : R ⟶ D) :
    simplicialGeometricWeakEquivalences ((Over.pullback r).map (entireShape j)).left ↔
      simplicialGeometricWeakEquivalences (pullback.fst r j) := by
  let f := ((Over.pullback r).map (entireShape j)).left
  have h : f ≫ pullback.snd (𝟙 D) r = (pullbackSymmetry j r).hom ≫ pullback.fst r j := by
    rw [pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (pullback.snd (𝟙 D) r),
    h, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHEquivalences_restrictProjection_of_cofinal
    {E S D : SSet.{u}} [S.Quasicategory] {p : E ⟶ S ⊗ D} (hp : leftFibrations p)
    {J J' : Over D} (f : J ⟶ J') (hf : IsCofinal f.left) :
    covariantHEquivalences S ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).map f) := by
  apply covariantHEquivalences_restrictProjection hp f
  intro v
  let r := rowProjection p v
  have hr : leftFibrations r :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (horizontalRow v)) hp
  have hq : leftFibrations (pullback.fst J'.hom r) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback J'.hom r).flip hr
  apply simplicialGeometricWeakEquivalences_of_isCofinal
  exact hf.of_isPullback_isSmooth (isPullback_baseChangeMap f.w r)
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hq))

private abbrev columnObject {E S D : SSet.{u}} (p : E ⟶ S ⊗ D)
    (j : (Δ[0] : SSet.{u}) ⟶ D) : Over S :=
  (restrictProjection (p ≫ fst S D) (p ≫ snd S D)).obj (Over.mk j)

private theorem leftFibrations_columnObject {E S D : SSet.{u}} {p : E ⟶ S ⊗ D}
    (hp : leftFibrations p) (j : (Δ[0] : SSet.{u}) ⟶ D) :
    leftFibrations (columnObject p j).hom :=
  leftFibrations.of_isPullback (isPullback_verticalColumn p j) hp

private abbrev pointedFamily {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) : Over S :=
  (Over.pullback b).obj (Over.mk pointedSpacesProjection)

private theorem leftFibrations_pointedFamily {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) :
    leftFibrations (pointedFamily b).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
    leftFibrations_pointedSpacesProjection

private theorem zigzag_of_iso {S : SSet.{u}} {P Q : Over S} (e : P ≅ Q)
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) : LeftFibrationCovariantZigzag P Q := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres e.hom hp hq
  intro v
  let F := Over.pullback v ⋙ Over.forget Δ[0]
  exact simplicialGeometricWeakEquivalences.of_isIso (F.map e.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_row_of_isColimitDiagram {I S : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (c : simplicialRightCone I ⟶ (ihom S).obj spaces.{u}) (v : S _⦋0⦌)
    (hc : IsColimitDiagram (c ≫ evalAtVertex v spaces.{u})) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (rowProjection (pointedFamily (uncurry c)).hom v)
        (simplicialRightConeDiagram.app I)) := by
  let e := horizontalRow (D := simplicialRightCone I) v
  let b := e ≫ uncurry c
  have he : c ≫ evalAtVertex v spaces.{u} = b := comp_evalAtVertex v c
  let r := rowProjection (pointedFamily (uncurry c)).hom v
  have hr : leftFibrations r := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (leftFibrations_pointedFamily (uncurry c))
  let iso : (Over.mk r) ≅ pointedFamily b := (Over.pullbackComp e (uncurry c)).symm.app _
  exact ((classifiedLeftFibrationColimitConditions_tfae b r hr
    (zigzag_of_iso iso hr (leftFibrations_pointedFamily b))).out 1 3).1 (he ▸ hc)

private theorem isKappaFiltered_op_iff_of_covariant {S : SSet.{u}} [S.Quasicategory]
    {X Y : Over S} (f : X ⟶ Y) (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hf : covariantHEquivalences S f) (κ : Cardinal.{v}) :
    IsKappaFiltered X.left.op κ ↔ IsKappaFiltered Y.left.op κ := by
  let : InnerFibration X.hom := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hX)
  let : InnerFibration Y.hom := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hY)
  let : X.left.Quasicategory := quasicategory_of_innerFibration X.hom
  let : Y.left.Quasicategory := quasicategory_of_innerFibration Y.hom
  let : X.left.op.Quasicategory := quasicategory_op
  let : Y.left.op.Quasicategory := quasicategory_op
  apply isKappaFiltered_iff_of_categoricalEquivalence (f := SSet.opFunctor.map f.left)
  apply (SSet.categoricalEquivalences_op_iff _).2
  apply categoricalEquivalences_of_leftFibrations_of_vertexFibers f hX hY
  intro v
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    ((covariantHEquivalences_iff_geometric_vertexFibres f hX hY).1 hf v)

/-- Equivalent classified left fibrations have equally filtered opposite total spaces. -/
theorem LeftFibrationCovariantZigzag.isKappaFiltered_op_iff {S : SSet.{u}} [S.Quasicategory]
    {X Y : Over S} (h : LeftFibrationCovariantZigzag X Y) (κ : Cardinal.{v}) :
    IsKappaFiltered X.left.op κ ↔ IsKappaFiltered Y.left.op κ := by
  induction h with
  | rel _ _ h =>
    obtain ⟨hX, hY, f, hf⟩ := h
    exact isKappaFiltered_op_iff_of_covariant f hX hY hf κ
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem isKappaFiltered_op_iff_replacement {S : SSet.{u}} [S.Quasicategory]
    {X Y : Over S} (f : X ⟶ Y) (hX : leftFibrations X.hom)
    (hf : covariantHEquivalences S f) (κ : Cardinal.{v}) :
    IsKappaFiltered X.left.op κ ↔ IsKappaFiltered ((leftFibrationReplacement S).obj Y).left.op κ := by
  let η := (leftFibrationReplacementUnit S).app Y
  have hη : covariantHEquivalences S η := covariantHEquivalences_of_isLeftAnodyne _
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_leftFibrationReplacementUnit Y))
  exact isKappaFiltered_op_iff_of_covariant (f ≫ η) hX (leftFibrations_leftFibrationReplacement Y)
    (covariantHEquivalences_comp hf hη) κ

private theorem isKappaFiltered_op_iff_replacement_map {S : SSet.{u}} [S.Quasicategory]
    {X Y : Over S} (f : X ⟶ Y) (hf : covariantHEquivalences S f) (κ : Cardinal.{v}) :
    IsKappaFiltered ((leftFibrationReplacement S).obj X).left.op κ ↔
      IsKappaFiltered ((leftFibrationReplacement S).obj Y).left.op κ :=
  isKappaFiltered_op_iff_of_covariant ((leftFibrationReplacement S).map f)
    (leftFibrations_leftFibrationReplacement X) (leftFibrations_leftFibrationReplacement Y)
    ((covariantHEquivalences_iff_leftFibrationReplacement f).1 hf) κ

private def subcomplexSliceCocone {I : SSet.{u}} {J : Type u} [PartialOrder J]
    (A : J →o I.Subcomplex) {D : SSet.{u}} (i : I ⟶ D) :
    Cocone (Over.lift _ ((subcomplexUnionCocone A.monotone).ι ≫ (Functor.const J).map i)) where
  pt := Over.mk i
  ι.app a := Over.homMk (A a).ι rfl

private def isColimit_subcomplexSliceCocone {I : SSet.{u}} {J : Type u} [PartialOrder J]
    [CategoryTheory.IsFiltered J] (A : J →o I.Subcomplex) {D : SSet.{u}} (i : I ⟶ D)
    (h : (⨆ a, A a) = ⊤) : IsColimit (subcomplexSliceCocone A i) :=
  isColimitOfReflects (Over.forget D) (isColimit_subcomplexUnionCocone A.monotone h)

private theorem isKappaFiltered_op_columnApex {I S E : SSet.{u}} [S.Quasicategory]
    {κ : Cardinal.{u}} (hI : IsKappaFiltered I κ) {p : E ⟶ S ⊗ simplicialRightCone I}
    (hp : leftFibrations p)
    (hRows : ∀ v, simplicialGeometricWeakEquivalences
      (pullback.fst (rowProjection p v) (simplicialRightConeDiagram.app I)))
    (hColumns : ∀ v : I _⦋0⦌,
      IsKappaFiltered (columnObject p (SSet.const v ≫ simplicialRightConeDiagram.app I)).left.op κ) :
    IsKappaFiltered (columnObject p (simplicialRightConePoint.app I)).left.op κ := by
  let : Fact κ.IsRegular := ⟨hI.2.1⟩
  let D := simplicialRightCone I
  let i := simplicialRightConeDiagram.app I
  let t := simplicialRightConePoint.app I
  let R := restrictProjection (p ≫ fst S D) (p ≫ snd S D)
  let W := leftFibrationReplacement S
  let B := I ⊗ nerve (Codiscrete κ.out)
  let J := SmallFinalSubcomplex B κ
  let f : B ⟶ I := fst _ _
  have hκout : κ ≤ Cardinal.mk κ.out := (Cardinal.mk_out κ).ge
  let : Nonempty κ.out := Cardinal.mk_ne_zero_iff.1
    (ne_of_gt (Cardinal.aleph0_pos.trans_le (hI.2.1.aleph0_le.trans hκout)))
  have hShared := (isKappaFiltered_iff_shared I κ).1 hI
  have hJ : IsKappaFiltered (nerve J) κ :=
    (isKappaFiltered_iff_shared _ _).2 (hShared.nerve_smallFinalSubcomplex hκout)
  let : IsCardinalFiltered J κ := isCardinalFiltered_of_upperBounds (fun g hg ↦ by
    obtain ⟨a, ha⟩ := (isKappaFiltered_nerve_iff hI.2.1).1 hJ (Set.range g)
      (hg.of_surjective (fun x ↦ ⟨g x, x, rfl⟩) (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩))
    exact ⟨a, fun x ↦ ha (g x) ⟨x, rfl⟩⟩)
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : (Over.pullback (p ≫ snd S D)).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint _
  let : R.IsLeftAdjoint := inferInstanceAs ((Over.pullback (p ≫ snd S D) ⋙ Over.map (p ≫ fst S D)).IsLeftAdjoint)
  let : PreservesColimitsOfShape J W :=
    LeanFormalizations.CategoryTheory.preservesColimitsOfShape_terminalCellReplacement (leftHornOver (S := S))
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let M := R ⋙ W ⋙ Over.forget S ⋙ SSet.opFunctor
  let A : J →o B.Subcomplex := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hC := isColimit_subcomplexSliceCocone A (f ≫ i) (hShared.iSup_smallFinalSubcomplex hκout)
  have hModel : IsKappaFiltered ((W.obj (R.obj (Over.mk (f ≫ i)))).left.op) κ := by
    apply (isKappaFiltered_iff_shared _ _).2
    apply LeanFormalizations.Quasicategories.isKappaFiltered_of_cardinalFiltered_isColimit
      (isColimitOfPreserves M hC)
    intro a
    obtain ⟨v, hv⟩ := a.property.2
    let j : (Δ[0] : SSet.{u}) ⟶ D := SSet.const v ≫ (A a).ι ≫ f ≫ i
    let g : Over.mk j ⟶ Over.mk ((A a).ι ≫ f ≫ i) := Over.homMk (SSet.const v) rfl
    have hg : IsCofinal g.left := isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hv.rightAnodyneExtensions_point)
    have hcol : IsKappaFiltered (columnObject p j).left.op κ := by
      dsimp only [j]
      rw [← Category.assoc (A a).ι f i, ← Category.assoc (SSet.const v) ((A a).ι ≫ f) i, SSet.const_comp]
      exact hColumns _
    apply (isKappaFiltered_iff_shared _ _).1
    exact (isKappaFiltered_op_iff_replacement (R.map g) (leftFibrations_columnObject hp j)
      (covariantHEquivalences_restrictProjection_of_cofinal hp g hg) κ).1 hcol
  let f' : Over.mk (f ≫ i) ⟶ Over.mk i := Over.homMk f rfl
  have hf : IsCofinal f := isCofinal_of_trivialKanFibrations (SSet.trivialKanFibration_fst_nerveCodiscrete I κ.out)
  have hBase : IsKappaFiltered (W.obj (R.obj (Over.mk i))).left.op κ :=
    (isKappaFiltered_op_iff_replacement_map (R.map f')
      (covariantHEquivalences_restrictProjection_of_cofinal hp f' hf) κ).1 hModel
  have hWhole : IsKappaFiltered (W.obj (R.obj (Over.mk (𝟙 D)))).left.op κ := by
    apply (isKappaFiltered_op_iff_replacement_map (R.map (entireShape i)) ?_ κ).1 hBase
    exact covariantHEquivalences_restrictProjection hp _ (fun v ↦
      (geometric_pullback_entireShape_iff i (rowProjection p v)).2 (hRows v))
  have ht : IsCofinal t := isCofinal_of_isRightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyneExtensions_simplicialJoinInr_point I))
  exact (isKappaFiltered_op_iff_replacement (R.map (entireShape t)) (leftFibrations_columnObject hp t)
    (covariantHEquivalences_restrictProjection_of_cofinal hp _ ht) κ).2 hWhole

private def transposeFamily {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) :
    I ⟶ (ihom T).obj C :=
  curry ((β_ T I).hom ≫ uncurry f)

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_apply {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C)
    (t : T _⦋0⦌) :
    transposeFamily f ≫ evalAtVertex t C = (SSet.functionSpaceVertexEquiv I C).symm
      (f.app (op ⦋0⦌) t) := by
  change (curry ((β_ T I).hom ≫ uncurry f) : I ⟶ (ihom T).obj C) ≫ evalAtVertex t C = _
  rw [comp_evalAtVertex, uncurry_curry]
  apply (SSet.functionSpaceVertexEquiv I C).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (SSet.const t) (𝟙 I) ≫ (β_ T I).hom ≫ uncurry f) ≫ 𝟙 _)) =
      SSet.yonedaEquiv.symm t ≫ f
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, curry', uncurry_curry, uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem terminalFrom_comp_point {S D : SSet.{u}} (j : (Δ[0] : SSet.{u}) ⟶ D) :
    stdSimplex.isTerminalObj₀.from S ≫ j = SSet.const (SSet.yonedaEquiv j) := by
  conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv j, SSet.yonedaEquiv_symm_zero]
  exact SSet.comp_const _ _

set_option backward.isDefEq.respectTransparency false in
private theorem verticalColumn_uncurry {S D C : SSet.{u}} (c : D ⟶ (ihom S).obj C)
    (j : (Δ[0] : SSet.{u}) ⟶ D) :
    verticalColumn j ≫ uncurry c =
      (SSet.functionSpaceVertexEquiv S C).symm (SSet.yonedaEquiv (j ≫ c)) := by
  have h := transposeFamily_apply c (SSet.yonedaEquiv j)
  rw [comp_evalAtVertex, transposeFamily, uncurry_curry, ← SSet.yonedaEquiv_comp] at h
  rw [show verticalColumn (S := S) j =
      lift (SSet.const (SSet.yonedaEquiv j)) (𝟙 S) ≫ (β_ D S).hom by
    apply CartesianMonoidalCategory.hom_ext <;> simp [verticalColumn, terminalFrom_comp_point]]
  simpa only [Category.assoc] using h

private theorem isKappaFiltered_column_iff {S D : SSet.{u + 1}}
    (c : D ⟶ (ihom S).obj spaces.{u}) (j : (Δ[0] : SSet.{u + 1}) ⟶ D) (κ : Cardinal.{v}) :
    IsKappaFiltered (columnObject (pointedFamily (uncurry c)).hom j).left.op κ ↔
      IsKappaFiltered (pointedFamily ((SSet.functionSpaceVertexEquiv S spaces.{u}).symm
        (SSet.yonedaEquiv (j ≫ c)))).left.op κ := by
  let p := (pointedFamily (uncurry c)).hom
  have square := (isPullback_verticalColumn p j).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry c))
  let e := square.isoPullback
  rw [← verticalColumn_uncurry c j]
  exact isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso e) κ

private theorem isIndObject_colimitApex_sameUniverse {C : SSet.{u}} [C.Quasicategory]
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u + 1}}
    (hI : IsKappaFiltered I κ) (c : simplicialRightCone I ⟶ printedPresheaves C)
    (hc : IsColimitDiagram c)
    (h : ∀ x : I _⦋0⦌, IsIndObject C κ ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) x)) :
    IsIndObject C κ (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)) := by
  let S := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : S.Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  apply (isKappaFiltered_column_iff c (simplicialRightConePoint.app I) κ).1
  apply isKappaFiltered_op_columnApex hI (leftFibrations_pointedFamily (uncurry c))
  · exact fun v ↦ geometric_row_of_isColimitDiagram c v
      ((isColimitDiagram_functorSpaces_iff c).1 hc v)
  · intro v
    apply (isKappaFiltered_column_iff c _ κ).2
    rw [Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact h v

private theorem hasCardinalLT_subcomplexN {X : SSet.{u}} {κ : Cardinal.{v}}
    (h : HasCardinalLT X.S κ) (A : X.Subcomplex) : HasCardinalLT (A : SSet.{u}).N κ := by
  apply h.of_injective (fun s ↦ s.toS.map A.ι)
  intro x y e
  apply (SSet.N.ext_iff x y).2
  obtain ⟨n, a, ha⟩ := x.toS.mk_surjective
  obtain ⟨m, b, hb⟩ := y.toS.mk_surjective
  change SSet.S.map A.ι x.toS = SSet.S.map A.ι y.toS at e
  rw [ha, hb] at e ⊢
  have hd : n = m := SSet.S.dim_eq_of_mk_eq e
  subst m
  exact (SSet.S.ext_iff a b).2 (Subtype.ext ((SSet.S.ext_iff _ _).1 e))

/-- HTT Proposition 5.3.5.3. A colimit cone on a small `κ`-filtered diagram of
Ind-objects has its original apex in `Indκ(C)`. The cardinal may live in an
independent universe. -/
theorem isIndObject_colimitApex {C : SSet.{u}} [C.Quasicategory]
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{v}}
    (hI : IsKappaFiltered I κ) (c : simplicialRightCone I ⟶ printedPresheaves C)
    (hc : IsColimitDiagram c)
    (h : ∀ x : I _⦋0⦌, IsIndObject C κ ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) x)) :
    IsIndObject C κ (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)) := by
  let X := (pullback pointedSpacesProjection
    (printedPresheafMap C (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)))).op
  let τ : Cardinal.{u + 1} := Order.succ (max Cardinal.aleph0 (Cardinal.mk X.S))
  let μ := Cardinal.lift.{u + 1} κ
  have hi : IsKappaFiltered I μ := (isKappaFiltered_lift_iff _ _).2 hI
  have hv (x : I _⦋0⦌) : IsIndObject C μ ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) x) :=
    (isKappaFiltered_lift_iff _ _).2 (h x)
  change IsKappaFiltered X κ
  by_cases hμ : μ ≤ Cardinal.lift.{v} τ
  · obtain ⟨ρ, _, hρ⟩ := Cardinal.le_lift_iff.1 hμ
    have hiρ : IsKappaFiltered I ρ := (isKappaFiltered_lift_iff _ _).1 (hρ ▸ hi)
    have hvρ (x : I _⦋0⦌) : IsIndObject C ρ ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) x) :=
      (isKappaFiltered_lift_iff _ _).1 (hρ ▸ hv x)
    have hX : IsKappaFiltered X (Cardinal.lift.{v} ρ) :=
      (isKappaFiltered_lift_iff _ _).2 (isIndObject_colimitApex_sameUniverse hiρ c hc hvρ)
    have hXμ : IsKappaFiltered X μ := hρ ▸ hX
    exact (isKappaFiltered_lift_iff X κ).1 hXμ
  · have hlt : Cardinal.lift.{v} τ ≤ μ := (lt_of_not_ge hμ).le
    have hτ : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
    have small : HasCardinalLT X.S τ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2
      ((le_max_right _ _).trans_lt (Order.lt_succ _))
    have hiτ : IsKappaFiltered I τ := (isKappaFiltered_lift_iff _ _).1
      (hi.of_le hτ.lift hlt)
    have hvτ (x : I _⦋0⦌) : IsIndObject C τ ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) x) :=
      (isKappaFiltered_lift_iff _ _).1 ((hv x).of_le hτ.lift hlt)
    have hX : IsKappaFiltered X τ := isIndObject_colimitApex_sameUniverse hiτ c hc hvτ
    exact (isKappaFiltered_iff_subcomplex X κ).2 ⟨hX.1, hI.2.1, fun A _ ↦
      ((isKappaFiltered_iff_subcomplex X τ).1 hX).2.2 A (hasCardinalLT_subcomplexN small A)⟩

/-- The apex of a colimit cone on a diagram in the full Ind-subcategory lies
in that same full subcategory. The equation identifies the base of the given
cone with the original diagram composed with its literal full inclusion. -/
theorem mem_indObjects_colimitApex {C : SSet.{u}} [C.Quasicategory]
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{v}}
    (hI : IsKappaFiltered I κ) (p : I ⟶ (indObjects C κ : SSet.{u + 1}))
    (c : simplicialRightCone I ⟶ printedPresheaves C)
    (hp : simplicialRightConeDiagram.app I ≫ c = p ≫ (indObjects C κ).ι)
    (hc : IsColimitDiagram c) :
    SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) ∈ (indObjects C κ).obj (op ⦋0⦌) := by
  apply (mem_indObjects_obj_zero _ _ _).2
  apply isIndObject_colimitApex hI c hc
  intro x
  rw [hp]
  exact (mem_indObjects_obj_zero _ _ _).1 ((p.app (op ⦋0⦌) x).property)

end
end HigherToposTheory

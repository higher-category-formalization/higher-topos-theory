module

public import HigherToposTheory.Chapter6.SpacesSliceSphereReversal
import all HigherToposTheory.Chapter6.SpacesSliceSphereReversal
import all HigherToposTheory.Chapter6.SpacesSliceSphereRecognition
import all HigherToposTheory.Chapter6.SpacesSliceSphereCone
import all HigherToposTheory.Chapter6.SpacesSliceSphereCotensor
import all HigherToposTheory.Chapter6.SpacesSliceChart
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.SpacesDescent.BifibrantSliceMappingComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-!
# Recognition of the strict sphere limit in the Kan slice

For [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676),
compare precomposition by the opposite of the
actual cone with the enriched relative power adjunction at every probe.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.SpacesSliceMapping

noncomputable section

open BifibrantSliceNerve KanAmbientComparison BifibrantSliceMappingComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

attribute [local instance] kanQuillenModelCategory liftedModelCategory cotensor_fibration cotensor_kan

set_option backward.isDefEq.respectTransparency false

variable {X Y : SSet.{u}}

private def underlying (A B : Over Y) : sliceEnrichedMapping A B ⟶ (ihom A.left).obj B.left :=
  (sliceSimplicialSectionIso A B).inv ≫ pullback.fst ((ihom A.left).map B.hom)
    (functionSpaceDiagramPoint A.hom)

private theorem section_power {B : SSet.{u}} (p : X ⟶ Y) (K : SSet.{u}) (b : B ⟶ Y) :
    let P := leftFibrationCotensorProjection p K
    let T := sectionSpace P b
    let m := pullback.fst ((ihom B).map P) (functionSpaceDiagramPoint b)
    uncurry (leftFibrationCotensorSectionsIso p b K).hom ≫
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) =
      lift (snd K T ≫ m) (fst K T ≫ universalMap p K) ≫ MonoidalClosed.comp B _ X := by
  intro P T m
  apply uncurry_injective
  change uncurry (uncurry (curry (cotensorSectionFamilyEquiv p b K T (𝟙 _))) ≫ _) = _
  rw [uncurry_curry, uncurry_comp_family]
  change (sectionSpaceHomEquiv p b (K ⊗ T) (cotensorSectionFamilyEquiv p b K T (𝟙 _))).val = _
  rw [cotensorSectionFamilyEquiv_val, universalMap, uncurry_natural_left (fst K T),
    uncurry_curry, uncurry_natural_left (snd K T)]
  change _ ≫ uncurry (uncurry (𝟙 _ ≫ m) ≫ cotensorFst p K) =
    _ ≫ _ ≫ _ ≫ uncurry (𝟙 _ ≫ cotensorFst p K)
  rw [Category.id_comp, Category.id_comp, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  congr 1

private theorem underlying_power (p : X ⟶ Y) (K : SSet.{u}) (A : Over Y) :
    uncurry (relativePowerMappingIso p K A.hom).hom ≫ underlying A (Over.mk p) =
      (β_ K _).hom ≫ (underlying A (Over.mk (leftFibrationCotensorProjection p K)) ⊗ₘ
        universalMap p K) ≫ MonoidalClosed.comp A.left (leftFibrationCotensor p K) X := by
  let P := leftFibrationCotensorProjection p K
  let T := sectionSpace P A.hom
  let i := (sliceSimplicialSectionIso A (Over.mk P)).hom
  let m := pullback.fst ((ihom A.left).map P) (functionSpaceDiagramPoint A.hom)
  apply (cancel_epi (K ◁ i)).1
  have ha : i ≫ (relativePowerMappingIso p K A.hom).hom =
      (leftFibrationCotensorSectionsIso p A.hom K).hom ≫ (ihom K).map
        (sliceSimplicialSectionIso A (Over.mk p)).hom := Iso.hom_inv_id_assoc _ _
  have hb : i ≫ underlying A (Over.mk P) = m := Iso.hom_inv_id_assoc _ _
  rw [← uncurry_natural_left_assoc, ha, uncurry_natural_right, Category.assoc,
    show (sliceSimplicialSectionIso A (Over.mk p)).hom ≫ underlying A (Over.mk p) =
      pullback.fst ((ihom A.left).map p) (functionSpaceDiagramPoint A.hom) from Iso.hom_inv_id_assoc _ _]
  have he : K ◁ i ≫ (β_ K _).hom ≫ (underlying A (Over.mk P) ⊗ₘ universalMap p K) =
      lift (snd K T ≫ m) (fst K T ≫ universalMap p K) := by
    rw [← hb]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  erw [reassoc_of% he]
  exact section_power p K A.hom

variable [X.KanComplex] [Y.KanComplex]

private abbrev forgetSlice (Y : SSet.{u}) [Y.KanComplex] :=
  BifibrantSliceNerve.projection (liftedApex SSet.{u} Y (kanBifibrant Y))

private theorem lifted_projection (a b : Slice Y) :
    (liftedMappingIso a b).hom ≫ (forgetSlice Y).map a b =
      (L).map (underlying (originalArrow a) (originalArrow b)) := by
  have h := strictMappingIso_projection a b
  rw [show eqToHom (originalDomainHom_eq a b) = 𝟙 _ from rfl, Category.comp_id] at h
  rw [liftedMappingIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  erw [h, ← Functor.map_comp]
  apply congrArg (L).map
  rw [Iso.inv_comp_eq, mappingIso, Iso.trans_hom, underlying, Category.assoc, Iso.hom_inv_id_assoc]
  exact (strictIsPullback (originalArrow a) (originalArrow b)).isoPullback_hom_fst.symm

variable (p : X ⟶ Y) [Fibration p] (z : (strictSliceNerve Y).op _⦋0⦌)

private theorem probe_projection :
    (liftedProbeIso p z).hom ≫ (forgetSlice Y).map (testObj z) (objOf p) =
      (L).map (underlying (sphereProbe z) (Over.mk p)) := by
  have he {A B : Over Y} (h : A = B) :
      eqToHom (congrArg (fun D ↦ (L).obj (sliceEnrichedMapping (sphereProbe z) D)) h) ≫
        (L).map (underlying (sphereProbe z) B) = (L).map (underlying (sphereProbe z) A) ≫
          eqToHom (congrArg (fun D ↦ (L).obj ((ihom (sphereProbe z).left).obj D.left)) h) := by
    subst B
    simp
  rw [liftedProbeIso, Iso.trans_hom, eqToIso.hom, Category.assoc, lifted_projection]
  refine (he (original_objOf p).symm).trans ?_
  rfl

private theorem lift_braiding (B T : SSet.{u}) :
    Functor.LaxMonoidal.μ L B T ≫ (L).map (β_ B T).hom =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ L T B := by
  apply (cancel_mono (CartesianMonoidalCategory.prodComparisonIso L T B).hom).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      CartesianMonoidalCategory.braiding_hom_fst, Functor.Monoidal.μ_fst, Functor.Monoidal.μ_snd]
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      CartesianMonoidalCategory.braiding_hom_snd, Functor.Monoidal.μ_fst, Functor.Monoidal.μ_snd]

private theorem lifted_power (K : SSet.{u}) :
    let P := leftFibrationCotensorProjection p K
    let T := sliceEnrichedMapping (sphereProbe z) (Over.mk P)
    Functor.LaxMonoidal.μ L K T ≫ (L).map (uncurry
        (relativePowerMappingIso p K (sphereProbe z).hom).hom) ≫ (liftedProbeIso p z).hom =
      (β_ _ _).hom ≫ ((liftedProbeIso P z).hom ⊗ₘ strictFamily p K) ≫
        eComp SSet.{u+1} (testObj z) (objOf P) (objOf p) := by
  intro P T
  let A := sphereProbe z
  let i := underlying A (Over.mk P)
  let j := universalMap p K
  let m := MonoidalClosed.comp A.left (leftFibrationCotensor p K) X
  have hg : strictFamily p K ≫ (forgetSlice Y).map (objOf P) (objOf p) = (L).map j :=
    pullback.lift_fst _ _ _
  apply (IsPullback.of_hasPullback
    (eHomWhiskerLeft SSet.{u+1} (testObj z).val.left (objOf p).val.hom)
      (eHomEquiv SSet.{u+1} (testObj z).val.hom)).hom_ext
  · change (_ ≫ _) ≫ (forgetSlice Y).map (testObj z) (objOf p) =
      (_ ≫ _) ≫ (forgetSlice Y).map (testObj z) (objOf p)
    rw [Category.assoc, Category.assoc, probe_projection, ← Functor.map_comp, underlying_power,
      Category.assoc, Category.assoc, EnrichedFunctor.map_comp, tensorHom_comp_tensorHom_assoc,
      probe_projection, hg]
    change Functor.LaxMonoidal.μ L K T ≫ (L).map ((β_ K T).hom ≫ (i ⊗ₘ j) ≫ m) =
      (β_ _ _).hom ≫ ((L).map i ⊗ₘ (L).map j) ≫ (Functor.LaxMonoidal.μ L _ _ ≫ (L).map m)
    rw [Functor.map_comp, Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc]
    rw [← Category.assoc, lift_braiding, Category.assoc]
  · exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u+1})).hom_ext _ _

private theorem probe_cylinder :
    cylinderFamilyPrism (sphereProbeMap p z ≫ leftMappingSpaceToCylinderFiber _ _) =
      flipPrism (((liftedProbeIso p z).hom ▷ Δ[1]) ≫ coherentHomCylinder (testObj z) (objOf p)) := by
  let f := (liftedProbeIso p z).hom ≫ coherentHomToRightMapping (C := Slice Y) (testObj z) (objOf p)
  have he {C T : SSet.{u+1}} {a b c : C _⦋0⦌} (h : b = c) (k : T ⟶ leftMappingSpace a b) :
      cylinderFamilyPrism ((k ≫ eqToHom (congrArg (leftMappingSpace a) h)) ≫
        leftMappingSpaceToCylinderFiber a c) =
      cylinderFamilyPrism (k ≫ leftMappingSpaceToCylinderFiber a b) := by
    subst c
    simp
  have hz : opObjEquiv.symm ((coherentNerveVertexEquiv (Slice Y)).symm (testObj z)) = z := by
    rw [testObj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change cylinderFamilyPrism ((opFunctor.map f ≫ (reversedMappingIso _ _).hom ≫
    eqToHom (congrArg (leftMappingSpace _) hz)) ≫ _) = _
  rw [← Category.assoc, he hz, Category.assoc]
  refine (reversedMapping_cylinder f).trans ?_
  unfold f
  rw [Category.assoc, cylinderFamilyPrism_precomp]
  rfl

private theorem op_uncurry {B D T : SSet.{u+1}} (f : T ⟶ (ihom B).obj D) :
    uncurry (opFunctor.map f ≫ (functionSpaceOpIso B D).hom) = opFunctor.map (uncurry f) := by
  refine (functionSpaceOpIso_uncurry f).trans ?_
  rw [IsIso.inv_comp_eq]
  rfl

variable (n : ℕ)

private abbrev unliftedPower :=
  uncurry (relativePowerMappingIso p ∂Δ[n + 1] (sphereProbe z).hom).hom

private def liftedPower :=
  (uliftBoundaryIso n.succ).inv ▷ _ ≫ Functor.LaxMonoidal.μ L _ _ ≫ (L).map (unliftedPower p z n)

omit [X.KanComplex] [Fibration p] in
private theorem power_uncurry : uncurry (sphereProbePowerIso p z n).hom =
    opFunctor.map (liftedPower p z n) := by
  let K := (∂Δ[n + 1] : SSet.{u})
  let M := sliceEnrichedMapping (sphereProbe z) (Over.mk p)
  let f := (relativePowerMappingIso p K (sphereProbe z).hom).hom
  let a := (uliftBoundaryIso.{u} n.succ).inv
  change uncurry (opFunctor.map ((L).map f ≫ simplicialULiftExpComparison K M ≫
    (pre a).app ((L).obj M)) ≫ (functionSpaceOpIso _ _).hom) = _
  rw [op_uncurry, ← Category.assoc, uncurry_pre_app]
  exact congrArg (fun k ↦ opFunctor.map ((a ▷ _) ≫ k))
    (uncurry_map_simplicialULiftExpComparison.{u,u+1} f)

private abbrev sphereFamily := (uliftBoundaryIso.{u} n.succ).inv ≫ strictFamily p ∂Δ[n + 1]

private theorem power_long :
    let P := leftFibrationCotensorProjection p ∂Δ[n + 1]
    liftedPower p z n ≫ (liftedProbeIso p z).hom =
      (β_ _ _).hom ≫ ((liftedProbeIso P z).hom ⊗ₘ sphereFamily p n) ≫
        eComp SSet.{u+1} (testObj z) (objOf P) (objOf p) := by
  intro P
  rw [liftedPower, unliftedPower, Category.assoc, Category.assoc]
  refine (congrArg ((uliftBoundaryIso n.succ).inv ▷ _ ≫ ·) (lifted_power p z ∂Δ[n + 1])).trans ?_
  rw [BraidedCategory.braiding_naturality_left_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

private theorem power_cylinder :
    let P := leftFibrationCotensorProjection p ∂Δ[n + 1]
    cylinderFamilyPrism (uncurry (spherePowerComparison p z n)) = flipPrism
      (((β_ _ _).hom ≫ ((liftedProbeIso P z).hom ⊗ₘ sphereFamily p n) ≫
        eComp SSet.{u+1} (testObj z) (objOf P) (objOf p)) ▷ Δ[1] ≫
          coherentHomCylinder (testObj z) (objOf p)) := by
  intro P
  rw [spherePowerComparison, uncurry_natural_right, power_uncurry, cylinderFamilyPrism_precomp,
    probe_cylinder, flip_precomp, ← comp_whiskerRight_assoc, power_long]

/-- The localized precomposition by the opposite sphere cone is the actual
power adjunction, after comparing the two mapping-space models. -/
public theorem sphereConePrecomposition_eq :
    toKanHomotopyCategory.map (sphereProbeMap (leftFibrationCotensorProjection p ∂Δ[n + 1]) z ≫
      sphereConePrecomposition p z n) = toKanHomotopyCategory.map (spherePowerComparison p z n) := by
  let P := leftFibrationCotensorProjection p ∂Δ[n + 1]
  let K := (∂Δ[n + 1] : SSet.{u+1})
  let T := (L).obj (sliceEnrichedMapping (sphereProbe z) (Over.mk P))
  let : (simplicialNerveFunctor.obj (Slice Y)).Quasicategory := strictSliceNerve_quasicategory Y
  let : (simplicialNerveFunctor.obj (Slice Y)).op.Quasicategory := quasicategory_op
  refine reversed_composition (D := Slice Y) (T := T) (K := K) (z := z)
    (a := testObj z) (b := objOf P) (c := objOf p)
    (liftedProbeIso P z).hom (sphereFamily p n) (oppositeLimitConeDiagram (strictSphereCone p n))
    ?_ (oppositeSphereDiagram p n) (oppositeSphereApex p n) (sphereProbeMap P z)
    (spherePowerComparison p z n) (probe_cylinder P z) (power_cylinder p z n)
  rw [sphereFamily, Category.assoc]
  rfl

/-- The explicit relative sphere cotensor is a limit in the strict Kan slice. -/
public theorem strictSphereCone_limit : IsLimitDiagram (strictSphereCone p n) :=
  strictSphereCone_limit_of_comparison p n (fun z ↦ sphereConePrecomposition_eq p z n)

/-- The corresponding limit cone in the original simplicial overcategory,
with the fixed last-vertex leg projecting to the literal evaluation map. -/
public theorem sphereCone_limit :
    let q := strictSphereCone p n ≫ strictSliceComparison Y
    simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex (spacesEdge p)) ∧
      IsLimitDiagram q ∧
      ∃ ev : Edge (overcategoryVertex (spacesEdge (leftFibrationCotensorProjection p ∂Δ[n + 1])))
          (overcategoryVertex (spacesEdge p)),
        SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q ∧
        (ev.map (simplicialOvercategoryProjection _)).edge = (spacesEdge (sphereEval p n)).edge :=
  transportSphereCone p n _ (strictSphereCone_inr p n) (strictSphereCone_limit p n)
    (strictSphereCone_eval p n)

end

end HigherToposTheory.SpacesSliceMapping

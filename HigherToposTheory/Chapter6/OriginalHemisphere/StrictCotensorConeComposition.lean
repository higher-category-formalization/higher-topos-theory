module

import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictCotensorProbeComposition
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonSphereRepresented
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Chapter6.KanSliceBaseChange
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter6.OriginalHemisphere.ConstantFatOverFiber
import all HigherToposTheory.Chapter6.OriginalHemisphere.FatLimitCompositionWitness
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import HigherToposTheory.Chapter4.ConstantConeMappingSpace
import HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-! Coherent prisms for composition with the strict cotensor cone. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open BifibrantSliceNerve SplitUniverseQuillen KanSliceBaseChange

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u+1,u}
private abbrev C (Y : SSet.{u}) := lifted.{u,u+1} (KanSlice Y)

private abbrev largeHom {Y : SSet.{u}} (A B : KanSlice Y) : SSet.{u+1} :=
  @EnrichedCategory.Hom SSet.{u+1} _ _ (C Y) _ A B

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-- The normalized cotensor comparison with both indexing and probe parameters
in the universe of the common chart. -/
def liftedRelativeCotensorMappingIso (K : SSet.{u}) (A : KanSlice Y) :
    largeHom A (strictCotensor p K) ≅
      (ihom (L.obj K)).obj (largeHom A (fibrationObject p)) :=
  L.mapIso (relativeCotensorMappingIso p K A.val) ≪≫
    (letI := isIso_simplicialULiftExpComparison.{u,u+1} K
        (sliceEnrichedMapping A.val (Over.mk p))
     asIso (simplicialULiftExpComparison.{u,u+1} K
        (sliceEnrichedMapping A.val (Over.mk p))))


private theorem liftedRelativeCotensorMappingIso_restrict {K M : SSet.{u}}
    (a : M ⟶ K) (A : KanSlice Y) :
    L.map (strictCotensorMappingRestrict p a A.val) ≫ (liftedRelativeCotensorMappingIso p M A).hom =
      (liftedRelativeCotensorMappingIso p K A).hom ≫
        (pre (L.map a)).app (largeHom A (fibrationObject p)) := by
  simp only [liftedRelativeCotensorMappingIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Category.assoc]
  rw [← Category.assoc (L.map _), ← CategoryTheory.Functor.map_comp,
    relativeCotensorMappingIso_restrict, CategoryTheory.Functor.map_comp, Category.assoc,
    simplicialULiftExpComparison_pre]
  rfl

/-- The coherent triangle uses the chosen probe, strict apex, and the
constant value of the actual cone, in that order. -/
def strictCotensorProbePrism (K : SSet.{u}) (A : KanSlice Y)
    {T : SSet.{u+1}} (f : T ⟶ largeHom A (strictCotensor p K))
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) : (T ⊗ L.obj K) ⊗ Δ[2] ⟶ D :=
  coherentCompositionPrism (C := C Y) (a := A) (b := strictCotensor p K)
    (c := fibrationObject p) f (L.map (strictCotensorFamily p K)) ≫ J

/-- The first face is the actual fixed-endpoint cylinder of the probe. -/
theorem strictCotensorProbePrism_first (K : SSet.{u}) (A : KanSlice Y)
    {T : SSet.{u+1}} (f : T ⟶ largeHom A (strictCotensor p K))
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :
    ((T ⊗ L.obj K) ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ strictCotensorProbePrism p K A f J =
      (fst T (L.obj K) ▷ Δ[1]) ≫ (f ▷ Δ[1]) ≫
        coherentHomCylinder (C := C Y) A (strictCotensor p K) ≫ J := by
  rw [strictCotensorProbePrism, ← Category.assoc, coherentCompositionPrism_first,
    comp_whiskerRight, Category.assoc, Category.assoc]

/-- The second face is the cylinder of the actual chosen strict fat cone. -/
theorem strictCotensorProbePrism_second (K : SSet.{u}) (A : KanSlice Y)
    {T : SSet.{u+1}} (f : T ⟶ largeHom A (strictCotensor p K))
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :
    ((T ⊗ L.obj K) ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ strictCotensorProbePrism p K A f J =
      (snd T (L.obj K) ▷ Δ[1]) ≫ strictCotensorChartCylinder p K J := by
  rw [strictCotensorProbePrism, ← Category.assoc, coherentCompositionPrism_second,
    comp_whiskerRight, strictCotensorChartCylinder, Category.assoc, Category.assoc]

private theorem liftedRelativeCotensorMappingIso_comp_small (K T : SSet.{u}) (A : KanSlice Y)
    (f : T ⟶ sliceEnrichedMapping A.val (strictCotensor p K).val) :
    uncurry (L.map f ≫ (liftedRelativeCotensorMappingIso p K A).hom) =
      (β_ (L.obj K) (L.obj T)).hom ≫ (L.map f ⊗ₘ L.map (strictCotensorFamily p K)) ≫
        eComp SSet.{u+1} (C := C Y) A (strictCotensor p K) (fibrationObject p) := by
  rw [liftedRelativeCotensorMappingIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    ← Category.assoc, ← Functor.map_comp, uncurry_map_simplicialULiftExpComparison,
    relativeCotensorMappingIso_comp]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k⟩, ⟨t⟩⟩
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  let m := eComp SSet.{u} (C := KanSlice Y) A (strictCotensor p K) (fibrationObject p)
  let a := f.app n t
  let b := (strictCotensorFamily p K).app n k
  change ULift.up (m.app n (a, b)) =
    (L.map m).app n ((Functor.LaxMonoidal.μ L _ _).app n (ULift.up a, ULift.up b))
  rw [uliftTensor_app]
  rfl


private theorem liftedRelativeCotensorMappingIso_comp (K : SSet.{u}) (A : KanSlice Y)
    {T : SSet.{u+1}} (f : T ⟶ largeHom A (strictCotensor p K)) :
    uncurry (f ≫ (liftedRelativeCotensorMappingIso p K A).hom) =
      (β_ (L.obj K) T).hom ≫ (f ⊗ₘ L.map (strictCotensorFamily p K)) ≫
        eComp SSet.{u+1} (C := C Y) A (strictCotensor p K) (fibrationObject p) := by
  have h := liftedRelativeCotensorMappingIso_comp_small p K
    (sliceEnrichedMapping A.val (strictCotensor p K).val) A (𝟙 _)
  rw [L.map_id, Category.id_comp] at h
  rw [uncurry_natural_left, h]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨k, t⟩
  rfl

/-- In the same chart, the long face uses the relative cotensor comparison
at the chosen probe and simplicial parameter. -/
theorem strictCotensorProbePrism_long (K : SSet.{u}) (A : KanSlice Y)
    {T : SSet.{u+1}} (f : T ⟶ largeHom A (strictCotensor p K))
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :
    (((β_ (L.obj K) T).hom) ⊗ₘ SSet.stdSimplex.δ (1 : Fin 3)) ≫
      strictCotensorProbePrism p K A f J =
      (uncurry (f ≫ (liftedRelativeCotensorMappingIso p K A).hom) ▷ Δ[1]) ≫
        coherentHomCylinder (C := C Y) A (fibrationObject p) ≫ J := by
  rw [liftedRelativeCotensorMappingIso_comp]
  simp only [comp_whiskerRight, Category.assoc]
  have h : ((β_ (L.obj K) T).hom ⊗ₘ SSet.stdSimplex.δ (1 : Fin 3)) =
      ((β_ (L.obj K) T).hom ▷ Δ[1]) ≫
        ((T ⊗ L.obj K) ◁ SSet.stdSimplex.δ (1 : Fin 3)) := by
    rw [tensorHom_def]
  rw [h, Category.assoc, strictCotensorProbePrism, ← Category.assoc
    ((T ⊗ L.obj K) ◁ SSet.stdSimplex.δ (1 : Fin 3)), coherentCompositionPrism_long,
    comp_whiskerRight, Category.assoc, Category.assoc]

private abbrev chartVertex {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) (A : KanSlice Y) : D _⦋0⦌ :=
  J.app (op ⦋0⦌) ((coherentNerveVertexEquiv (C Y)).symm A)

/-- The strict mapping space in the actual fixed-endpoint cylinder of the
chart. -/
def strictChartMappingCylinder {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) (A B : KanSlice Y) :
    largeHom A B ⟶ cylinderMappingFiber (chartVertex J A) (chartVertex J B) :=
  coherentHomToRightMapping (C := C Y) A B ≫ rightMappingSpaceCylinderInclusion _ _ ≫
    cylinderMappingFiberMap J _ _

/-- The actual cylinder of this comparison is the one used in the prism. -/
theorem strictChartMappingCylinder_prism {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) (A B : KanSlice Y) :
    cylinderFamilyPrism (strictChartMappingCylinder J A B) =
      coherentHomCylinder (C := C Y) A B ≫ J := by
  rw [strictChartMappingCylinder, ← Category.assoc, familyPrism_postcomp, coherentHomCylinder]


/-- A strict probe as a family in the actual point overcategory fiber of
the selected apex vertex, over the same probe vertex in the chart. -/
def strictCotensorProbeApexFamily (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :
    largeHom A (strictCotensor p K) ⟶
      fatOvercategoryFiber (SSet.const (chartVertex J (strictCotensor p K)) : Δ[0] ⟶ D)
        (SSet.const (chartVertex J A)) :=
  curry (snd (Δ[0] : SSet.{u+1}) _ ≫ strictChartMappingCylinder J A (strictCotensor p K)) ≫
    (constantFatOverFiberIso (chartVertex J A) (chartVertex J (strictCotensor p K))).inv

/-- The first face of the strict prism is exactly the cylinder from the
actual point fiber at the apex, on an arbitrary simplicial parameter. -/
theorem strictCotensorProbeApexFamily_cylinder (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    fatJoinCylinder T (Δ[0] : SSet.{u+1}) ≫
      (fatOvercategoryHomEquiv _ T (f ≫ strictCotensorProbeApexFamily p K A J ≫ pullback.fst _ _)).val =
      (fst T (Δ[0] : SSet.{u+1}) ▷ Δ[1]) ≫ (f ▷ Δ[1]) ≫
        coherentHomCylinder (C := C Y) A (strictCotensor p K) ≫ J := by
  let x := chartVertex J A
  let y := chartVertex J (strictCotensor p K)
  let e := constantFatOverFiberIso (K := Δ[0]) x y
  let m := strictChartMappingCylinder J A (strictCotensor p K)
  let g := f ≫ strictCotensorProbeApexFamily p K A J
  have hg : g ≫ e.hom = f ≫ curry (snd (Δ[0] : SSet.{u+1}) _ ≫ m) := by
    change (f ≫ curry (snd (Δ[0] : SSet.{u+1}) _ ≫ m) ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hc := constantFatOverFiberIso_cylinder x y g
  rw [hg, uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
    cylinderMappingFiberHomEquiv_naturality] at hc
  have h : (fatOverFiberReorder (Δ[0] : SSet.{u+1}) T).inv ≫
      ((Δ[1] : SSet.{u+1}) ◁ snd (Δ[0] : SSet.{u+1}) T) =
      (fst T (Δ[0] : SSet.{u+1}) ▷ Δ[1]) ≫ (β_ T (Δ[1] : SSet.{u+1})).hom := by
    rfl
  change _ ≫ (fatOvercategoryHomEquiv _ T (g ≫ pullback.fst _ _)).val = _
  have hd := hc.symm
  rw [← Iso.eq_inv_comp] at hd
  rw [hd, ← Category.assoc, h, Category.assoc, ← cylinderFamilyPrism,
    cylinderFamilyPrism_precomp, strictChartMappingCylinder_prism]

/-- A strict parameterized probe determines a family in the actual fat cone
fiber via its relative cotensor transpose. -/
def strictCotensorProbeFatFamily (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :
    largeHom A (strictCotensor p K) ⟶
      fatOvercategoryFiber (SSet.const (chartVertex J (fibrationObject p)) : L.obj K ⟶ D)
        (SSet.const (chartVertex J A)) :=
  (liftedRelativeCotensorMappingIso p K A).hom ≫
    (ihom (L.obj K)).map (strictChartMappingCylinder J A (fibrationObject p)) ≫
    (constantFatOverFiberIso (chartVertex J A) (chartVertex J (fibrationObject p))).inv


/-- Restricting the actual coherent cone families along a shape map agrees
with postcomposition by the corresponding strict relative cotensor map. -/
theorem strictCotensorProbeFatFamily_restrict {K M : SSet.{u}} (a : M ⟶ K) (A : KanSlice Y)
    {D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D) :
    L.map (strictCotensorMappingRestrict p a A.val) ≫ strictCotensorProbeFatFamily p M A J =
      strictCotensorProbeFatFamily p K A J ≫
        constantFatOverFiberRestrict (L.map a) (chartVertex J A) (chartVertex J (fibrationObject p)) := by
  let x := chartVertex J A
  let y := chartVertex J (fibrationObject p)
  let e := constantFatOverFiberIso (K := L.obj M) x y
  apply (cancel_mono e.hom).1
  have hr := constantFatOverFiberIso_restrict (L.map a) x y
  rw [Category.assoc, Category.assoc, hr]
  change L.map (strictCotensorMappingRestrict p a A.val) ≫
      ((liftedRelativeCotensorMappingIso p M A).hom ≫
        (ihom (L.obj M)).map (strictChartMappingCylinder J A (fibrationObject p)) ≫ e.inv) ≫ e.hom =
    ((liftedRelativeCotensorMappingIso p K A).hom ≫
        (ihom (L.obj K)).map (strictChartMappingCylinder J A (fibrationObject p)) ≫
        (constantFatOverFiberIso (K := L.obj K) x y).inv) ≫
      (constantFatOverFiberIso (K := L.obj K) x y).hom ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (L.map _), liftedRelativeCotensorMappingIso_restrict, Category.assoc,
    ← (pre (L.map a)).naturality]

/-- The prism's long face is the literal cylinder of the corresponding
family in the actual fat cone fiber. -/
theorem strictCotensorProbeFatFamily_cylinder (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    fatJoinCylinder T (L.obj K) ≫
      (fatOvercategoryHomEquiv _ T
        (f ≫ strictCotensorProbeFatFamily p K A J ≫ pullback.fst _ _)).val =
      ((T ⊗ L.obj K) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫
        strictCotensorProbePrism p K A f J := by
  let a := chartVertex J A
  let b := chartVertex J (fibrationObject p)
  let e := constantFatOverFiberIso (K := L.obj K) a b
  let g := f ≫ strictCotensorProbeFatFamily p K A J
  let h := f ≫ (liftedRelativeCotensorMappingIso p K A).hom
  have hg : g ≫ e.hom = h ≫ (ihom (L.obj K)).map
      (strictChartMappingCylinder J A (fibrationObject p)) := by
    change f ≫ ((liftedRelativeCotensorMappingIso p K A).hom ≫
      (ihom (L.obj K)).map (strictChartMappingCylinder J A (fibrationObject p)) ≫ e.inv) ≫
      e.hom = h ≫ _
    simp only [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hr := constantFatOverFiberIso_cylinder a b g
  rw [hg, uncurry_natural_right] at hr
  have hp : cylinderFamilyPrism (uncurry h ≫ strictChartMappingCylinder J A (fibrationObject p)) =
      ((β_ (L.obj K) T).hom ⊗ₘ SSet.stdSimplex.δ (1 : Fin 3)) ≫
        strictCotensorProbePrism p K A f J := by
    rw [cylinderFamilyPrism_precomp, strictChartMappingCylinder_prism,
      strictCotensorProbePrism_long]
  change _ ≫ (fatOvercategoryHomEquiv _ T (g ≫ pullback.fst _ _)).val = _
  rw [cylinderFamilyPrism, hr] at hp
  have hpr : (β_ (L.obj K ⊗ T) (Δ[1] : SSet.{u+1})).hom ≫
      (fatOverFiberReorder (L.obj K) T).hom = (β_ (L.obj K) T).hom ▷ Δ[1] := by
    rfl
  rw [← Category.assoc, hpr] at hp
  have hface : ((β_ T (L.obj K)).hom ▷ (Δ[1] : SSet.{u+1})) ≫
      ((β_ (L.obj K) T).hom ⊗ₘ SSet.stdSimplex.δ (1 : Fin 3)) =
        (T ⊗ L.obj K) ◁ SSet.stdSimplex.δ (1 : Fin 3) := by
    rfl
  have hp' := congrArg (fun m ↦ ((β_ T (L.obj K)).hom ▷ (Δ[1] : SSet.{u+1})) ≫ m) hp
  simpa only [← Category.assoc, ← comp_whiskerRight, SymmetricCategory.symmetry,
    id_whiskerRight, Category.id_comp, hface] using hp'



private theorem strictChartMappingCylinder_isIso {D : SSet.{u+1}} [D.Quasicategory]
    (J : KanSliceBaseChange.nerve Y ⟶ D) (hJ : SSet.categoricalEquivalences J) (A B : KanSlice Y) :
    IsIso (toKanHomotopyCategory.map (strictChartMappingCylinder J A B)) := by
  let x := (coherentNerveVertexEquiv (C Y)).symm A
  let y := (coherentNerveVertexEquiv (C Y)).symm B
  have h₀ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (coherentHomToRightMapping_geometric (C := C Y) A B (KanSliceBaseChange.liftedKan Y A B))
  have h₁ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (geometric_rightCylinder x y)
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (cylinderMappingFiber (chartVertex J A) (chartVertex J B)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have h₂ := (isIso_toKanHomotopyCategory_map_iff_of_kan (cylinderMappingFiberMap J x y)).2
    (hasSimplicialHomotopyInverse_cylinderMappingFiberMap J hJ x y)
  change IsIso (toKanHomotopyCategory.map
    (coherentHomToRightMapping (C := C Y) A B ≫ rightMappingSpaceCylinderInclusion x y ≫
      cylinderMappingFiberMap J x y))
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  infer_instance

/-- In an equivalence chart the families read from the long face exhaust
the actual fat cone fiber up to simplicial homotopy. -/
theorem strictCotensorProbeFatFamily_homotopyInverse (K : SSet.{u}) (A : KanSlice Y)
    {D : SSet.{u+1}} [D.Quasicategory] (J : KanSliceBaseChange.nerve Y ⟶ D)
    (hJ : SSet.categoricalEquivalences J) :
    HasSimplicialHomotopyInverse (strictCotensorProbeFatFamily p K A J) := by
  let B := fibrationObject p
  let a := chartVertex J A
  let b := chartVertex J B
  let m := strictChartMappingCylinder J A B
  let : (largeHom A B).KanComplex := KanSliceBaseChange.liftedKan Y A B
  let : (largeHom A (strictCotensor p K)).KanComplex := KanSliceBaseChange.liftedKan Y A (strictCotensor p K)
  let : (cylinderMappingFiber a b).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (fatOvercategoryFiber (SSet.const b : L.obj K ⟶ D) (SSet.const a)).KanComplex :=
    kanComplex_fatOvercategoryFiber _ _
  have hm : SSet.categoricalEquivalences m :=
    (categoricalEquivalences_iff_kanComplex_and_isIso m).2 ⟨inferInstance,
      strictChartMappingCylinder_isIso J hJ A B⟩
  have he := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (hm.ihom_map (L.obj K))
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  change IsIso (toKanHomotopyCategory.map ((liftedRelativeCotensorMappingIso p K A).hom ≫
    (ihom (L.obj K)).map m ≫ (constantFatOverFiberIso a b).inv))
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  infer_instance


private abbrev strictCotensorFunctorPrism (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    T ⊗ (Δ[2] : SSet.{u+1}) ⟶ (ihom (L.obj K)).obj D :=
  curry ((α_ (L.obj K) T (Δ[2] : SSet.{u+1})).inv ≫
    ((β_ (L.obj K) T).hom ▷ Δ[2]) ≫ strictCotensorProbePrism p K A f J)

private theorem strictCotensorFunctorPrism_face (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) (i : Fin 3) :
    uncurry ((T ◁ SSet.stdSimplex.δ i) ≫ strictCotensorFunctorPrism p K A J f) =
      (α_ (L.obj K) T (Δ[1] : SSet.{u+1})).inv ≫
        ((β_ (L.obj K) T).hom ▷ Δ[1]) ≫
          ((T ⊗ L.obj K) ◁ SSet.stdSimplex.δ i) ≫ strictCotensorProbePrism p K A f J := by
  rw [uncurry_natural_left, strictCotensorFunctorPrism, uncurry_curry]
  rfl

private theorem strictCotensorFunctorPrism_last (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    (T ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ strictCotensorFunctorPrism p K A J f =
      snd T Δ[1] ≫ curry (strictCotensorChartCylinder p K J) := by
  apply uncurry_injective
  rw [strictCotensorFunctorPrism_face, strictCotensorProbePrism_second, uncurry_natural_left,
    uncurry_curry]
  rfl

private theorem strictCotensorFunctorPrism_vertex (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    triangleVertexProduct T 0 ≫ strictCotensorFunctorPrism p K A J f =
      SSet.const (SSet.functionSpaceVertexEquiv (L.obj K) D (SSet.const (chartVertex J A))) := by
  have h : triangleVertexProduct T 0 = SSet.ι₀ ≫ (T ◁ SSet.stdSimplex.δ (2 : Fin 3)) := rfl
  apply uncurry_injective
  rw [h, Category.assoc, uncurry_natural_left, strictCotensorFunctorPrism_face,
    strictCotensorProbePrism_first, const_functionSpaceVertexEquiv_uncurry]
  have h₀ : (L.obj K ◁ (SSet.ι₀ : T ⟶ T ⊗ Δ[1])) ≫
      (α_ (L.obj K) T (Δ[1] : SSet.{u+1})).inv ≫
      ((β_ (L.obj K) T).hom ▷ Δ[1]) = (β_ (L.obj K) T).hom ≫ SSet.ι₀ := by
    rfl
  rw [reassoc_of% h₀]
  rw [SSet.ι₀_comp_assoc, SSet.ι₀_comp_assoc]
  have hc := coherentHomCylinder_zero (C := C Y) A (strictCotensor p K)
  rw [reassoc_of% hc, SSet.const_comp, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  exact (SSet.comp_const _ _).symm

/-- The strict composition prism gives a fat witness in the functor
simplicial set. Its fixed short leg is the literal charted cotensor cone. -/
def strictCotensorFatLimitWitness (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    fatJoin T (Δ[1] : SSet.{u+1}) ⟶ (ihom (L.obj K)).obj D :=
  fatLimitWitnessOfPrism (strictCotensorFunctorPrism p K A J f)
    (SSet.functionSpaceVertexEquiv (L.obj K) D (SSet.const (chartVertex J A)))
    (curry (strictCotensorChartCylinder p K J))
    (strictCotensorFunctorPrism_vertex p K A J f)
    (strictCotensorFunctorPrism_last p K A J f)

theorem strictCotensorFatLimitWitness_cone (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) :
    uncurry (fatJoinInr T Δ[1] ≫ strictCotensorFatLimitWitness p K A J f) =
      strictCotensorChartCylinder p K J := by
  rw [strictCotensorFatLimitWitness, fatLimitWitnessOfPrism, fatJoin.inr_desc, uncurry_curry]


/-- The two variable faces of the fat witness are the original probe
cylinder and the actual fat cone family produced by the cotensor comparison. -/
theorem strictCotensorFatLimitWitness_faces (K : SSet.{u}) (A : KanSlice Y)
    {T D : SSet.{u+1}} (J : KanSliceBaseChange.nerve Y ⟶ D)
    (f : T ⟶ largeHom A (strictCotensor p K)) (i : Fin 2) :
    uncurry (((lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ▷
      (Δ[1] : SSet.{u+1})) ≫ fatJoinCylinder T Δ[1] ≫ strictCotensorFatLimitWitness p K A J f) =
        (α_ (L.obj K) T (Δ[1] : SSet.{u+1})).inv ≫ ((β_ (L.obj K) T).hom ▷ Δ[1]) ≫
          (if i = 0 then
            (fst T (L.obj K) ▷ Δ[1]) ≫ (f ▷ Δ[1]) ≫
              coherentHomCylinder (C := C Y) A (strictCotensor p K) ≫ J
           else
            fatJoinCylinder T (L.obj K) ≫
              (fatOvercategoryHomEquiv _ T
                (f ≫ strictCotensorProbeFatFamily p K A J ≫ pullback.fst _ _)).val) := by
  rw [strictCotensorFatLimitWitness, fatLimitWitnessOfPrism_cylinder,
    strictCotensorFunctorPrism_face]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi, strictCotensorProbePrism_first]
  · rw [ite_eq_right hi, ite_eq_right hi, strictCotensorProbeFatFamily_cylinder]

end

end HigherToposTheory.RelativeHomotopyBoundary

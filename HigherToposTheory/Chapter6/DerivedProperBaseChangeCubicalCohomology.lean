module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalGeometry
public import HigherToposTheory.Chapter7.OpenExtensionByZeroBoundary
public import HigherToposTheory.Chapter7.OpenExtensionByZeroUniversal
public import HigherToposTheory.Chapter7.ResolutionGlobalSectionCohomology
public import HigherToposTheory.Chapter7.FlasqueInjectives
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import all HigherToposTheory.Chapter7.FlasqueInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import all Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# A relative class on the finite-stage boxes with one free coordinate

We pull the endpoint section on the relative boundary of the unit interval back
along the last coordinate, on a stage box whose other coordinates lie in the
interior. Its connecting class computes a class for the actual supported
coefficient on the cube, with sections evaluated at the pulled-back open.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian TopologicalSpace Topology Opposite Set
open scoped unitInterval

namespace HigherToposTheory.DerivedProperBaseChange

open ProperBaseChangeCounterexample OpenExtensionByZero

abbrev CubeSpace (m : ℕ) := TopCat.of (UnitCube m)

/-- The open complement of the mounted cubical boundary. -/
def cubeInterior (m : ℕ) : Opens (CubeSpace m) :=
  ⟨(unitCubeBoundary m)ᶜ, by
    have h : (unitCubeBoundary m)ᶜ = ⋂ i : Fin m, (fun x : UnitCube m ↦ x i) ⁻¹' Ioo 0 1 := by
      ext x
      simp [unitCubeBoundary, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
    rw [h]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)⟩

theorem mem_cubeInterior (m : ℕ) (x : UnitCube m) :
    x ∈ cubeInterior m ↔ ∀ i, x i ≠ 0 ∧ x i ≠ 1 := by
  change x ∉ unitCubeBoundary m ↔ _
  simp [unitCubeBoundary]

/-- Every open of a finite cube is locally contractible, including the literal
preimage of an ambient open under a cubical stage embedding. -/
theorem cubeOpen_locallyContractible {m : ℕ} (U : Opens (CubeSpace m)) :
    LocallyContractibleSpace U := by
  let : StronglyLocallyContractibleSpace (CubeSpace m) :=
    unitCubeStronglyLocallyContractible m
  let := U.isOpen.stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- The topology of a cubical open is induced by the cube metric. -/
theorem cubeOpen_metrizableSpace {m : ℕ} (U : Opens (CubeSpace m)) :
    MetrizableSpace U := by
  change MetrizableSpace {x : UnitCube m // x ∈ U}
  infer_instance

/-- The actual relative closed complement in a cubical open is locally contractible. -/
theorem cubeBoundaryOpen_locallyContractible {m : ℕ} (U : Opens (CubeSpace m)) :
    LocallyContractibleSpace (boundaryOpen (cubeInterior m) U) := by
  let e : boundarySpace (cubeInterior m) ≃ₜ unitCubeBoundary m :=
    Homeomorph.setCongr (compl_compl (unitCubeBoundary m))
  let := e.isOpenEmbedding.stronglyLocallyContractibleSpace
  let := (boundaryOpen (cubeInterior m) U).isOpen.stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- The relative closed complement inherits the cube metric through the two subtypes. -/
theorem cubeBoundaryOpen_metrizableSpace {m : ℕ} (U : Opens (CubeSpace m)) :
    MetrizableSpace (boundaryOpen (cubeInterior m) U) := by
  change MetrizableSpace {x : {x : UnitCube m // x ∉ cubeInterior m} // x.val ∈ U}
  infer_instance

private abbrev Interval := TopCat.of unitInterval
private abbrev intervalInterior : Opens Interval := puncturedOpen 0 1

private theorem endpoints_ne : (0 : unitInterval) ≠ 1 := by
  intro h
  simpa using congrArg Subtype.val h

/-- The supported coefficient in the ordinary abelian sheaf category. -/
abbrev cubicalCoefficient (m : ℕ) : (CubeSpace m).Sheaf AddCommGrpCat.{0} :=
  (FlasqueCohomology.liftedIntegerSheafEquivalence (CubeSpace m)).inverse.obj
    (sheaf (ULift.{0} ℤ) (cubeInterior m))

local instance moduleSheafHasExt (X : TopCat.{0}) (R : Type) [CommRing R] :
    HasExt.{1} (X.Sheaf (ModuleCat.{0} R)) := HasExt.standard _

local instance abelianSheafHasExt (X : TopCat.{0}) :
    HasExt.{1} (X.Sheaf AddCommGrpCat.{0}) := HasExt.standard _

section EndpointSeparator

variable {n : ℕ} (J : Fin n → BasicUnitInterval)

/-- The box controlling all but the final coordinate of this cube. -/
abbrev lastBox : Opens (CubeSpace (n + 1)) := cubeOpenBox (Nat.le_succ n) J

/-- With the first `n` coordinates in the interior, only the final coordinate
can put a point of the box on the boundary of the cube. -/
theorem lastBox_mem_boundary
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1)
    (x : UnitCube (n + 1)) (hx : x ∈ lastBox J) :
    x ∈ unitCubeBoundary (n + 1) ↔ x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases (motive := fun i ↦ (x i = 0 ∨ x i = 1) → _) id ?_ i hi
    intro j hj
    have h := hJ j _ (hx j)
    have he : Fin.castLE (Nat.le_succ n) j = j.castSucc := Fin.ext rfl
    rw [he] at h
    exact (hj.elim h.1 h.2).elim
  · exact fun h ↦ ⟨Fin.last n, h⟩

private def boundaryLastCoordinate
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1) :
    C(boundaryOpen (cubeInterior (n + 1)) (lastBox J), boundaryOpen intervalInterior ⊤) := by
  let f (x : boundaryOpen (cubeInterior (n + 1)) (lastBox J)) :
      boundaryOpen intervalInterior ⊤ :=
    ⟨⟨x.val.val (Fin.last n), by
      have hx : x.val.val ∈ unitCubeBoundary (n + 1) := by
        have hx := x.val.property
        change x.val.val ∉ (unitCubeBoundary (n + 1))ᶜ at hx
        simpa only [not_not, mem_compl_iff] using hx
      have h := (lastBox_mem_boundary J hJ x.val.val x.property).mp hx
      change x.val.val (Fin.last n) ∈ ({0, 1} : Set unitInterval)ᶜᶜ
      simpa only [compl_compl, mem_insert_iff, mem_singleton_iff] using h⟩, trivial⟩
  refine ⟨f, ?_⟩
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_apply (Fin.last n)).comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Pull back the actual interval boundary section along the last coordinate. -/
def lastBoxBoundarySection (R : Type) [CommRing R]
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1) :
    supported R ⊤ (boundaryOpen (cubeInterior (n + 1)) (lastBox J)) := by
  let b := boundarySeparatingSection (X := Interval) R 0 1 endpoints_ne
  let f := boundaryLastCoordinate J hJ
  refine ⟨fun x ↦ b.val (f x), ?_, fun _ h ↦ (h trivial).elim⟩
  rw [locallyConstantOn_iff]
  exact ((locallyConstantOn_iff R _).mp b.property.1).comp_continuous f.continuous

private theorem boundarySection_not_in_image (R : Type) [CommRing R] [Nontrivial R]
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1) (a : UnitCube n)
    (ha : ∀ i, a i ∈ (J i).set) (s : supported R ⊤ (lastBox J)) :
    boundaryRestrictLinear R (cubeInterior (n + 1)) (lastBox J) s ≠
      lastBoxBoundarySection J R hJ := by
  let g : C(unitInterval, lastBox J) :=
    ⟨fun t ↦ ⟨appendCoordinate n (a, t), fun j ↦ appendCoordinate_prefix n a t j ▸ ha j⟩,
      Continuous.subtype_mk ((appendCoordinate n).continuous.comp
        (continuous_const.prodMk continuous_id)) _⟩
  let left : boundaryOpen (cubeInterior (n + 1)) (lastBox J) :=
    ⟨⟨(g 0).val, fun h ↦ ((mem_cubeInterior (n + 1) (g 0).val).mp h
      (Fin.last n)).1 (appendCoordinate_last n a 0)⟩, (g 0).property⟩
  let right : boundaryOpen (cubeInterior (n + 1)) (lastBox J) :=
    ⟨⟨(g 1).val, fun h ↦ ((mem_cubeInterior (n + 1) (g 1).val).mp h
      (Fin.last n)).2 (appendCoordinate_last n a 1)⟩, (g 1).property⟩
  intro h
  have hl := congrArg (fun b : supported R ⊤ (boundaryOpen (cubeInterior (n + 1)) (lastBox J)) ↦
    b.val left) h
  have hr := congrArg (fun b : supported R ⊤ (boundaryOpen (cubeInterior (n + 1)) (lastBox J)) ↦
    b.val right) h
  change s.val (g 0) = _ at hl
  change s.val (g 1) = _ at hr
  have hleft : s.val (g 0) = 0 := by
    simpa [left, g, lastBoxBoundarySection, boundaryLastCoordinate, boundarySeparatingSection,
      endpoints_ne] using hl
  have hright : s.val (g 1) = 1 := by
    simpa [right, g, lastBoxBoundarySection, boundaryLastCoordinate, boundarySeparatingSection]
      using hr
  have hc := ((locallyConstantOn_iff R _).mp s.property.1).comp_continuous g.continuous
  exact zero_ne_one (hleft.symm.trans ((hc.apply_eq_of_preconnectedSpace 0 1).trans hright))

/-- Connecting class of a degree-zero boundary section, evaluated on the given open. -/
def relativeBoundaryClass (R : Type) [CommRing R] {X : TopCat.{0}} (W U : Opens X)
    (b : supported R ⊤ (boundaryOpen W U)) :
    Ext (sheaf R U) (sheaf R W) 1 :=
  (Ext.mk₀ ((openFreeEquiv (boundarySheaf R W) U).symm b)).comp
    (boundaryShortComplex_shortExact R W).extClass (zero_add 1)

theorem relativeBoundaryClass_ne_zero (R : Type) [CommRing R] {X : TopCat.{0}} (W U : Opens X)
    (b : supported R ⊤ (boundaryOpen W U))
    (h : ∀ s, boundaryRestrictLinear R W U s ≠ b) :
    relativeBoundaryClass R W U b ≠ 0 := by
  intro hz
  let f := (openFreeEquiv (boundarySheaf R W) U).symm b
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (sheaf R U)
    (boundaryShortComplex_shortExact R W) (Ext.mk₀ f) (zero_add 1) hz
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  rw [Ext.mk₀_comp_mk₀] at hx
  have hg : g ≫ boundaryRestriction R W = f := (Ext.mk₀_bijective _ _).injective hx
  apply h (openFreeEquiv (sheaf R ⊤) U g)
  exact (openFreeEquiv_natural (W := U) (F := sheaf R ⊤) g
    (boundaryRestriction R W)).symm.trans
    ((congrArg (openFreeEquiv (boundarySheaf R W) U) hg).trans
      ((openFreeEquiv (boundarySheaf R W) U).apply_symm_apply b))

/-- On every such box the interval separator has a nonzero connecting class
for the actual supported coefficient on the cube. -/
theorem lastBoxBoundaryClass_ne_zero (R : Type) [CommRing R] [Nontrivial R]
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1) (a : UnitCube n)
    (ha : ∀ i, a i ∈ (J i).set) :
    relativeBoundaryClass R (cubeInterior (n + 1)) (lastBox J)
      (lastBoxBoundarySection J R hJ) ≠ 0 :=
  relativeBoundaryClass_ne_zero R _ _ _ (boundarySection_not_in_image J R hJ a ha)

end EndpointSeparator

section ResolutionSections

open FlasqueCohomology ResolutionGlobalSections HomologicalComplex ComplexShape

private abbrev integerSheafEquiv (X : TopCat.{0}) := liftedIntegerSheafEquivalence X

/-- Evaluation in the ordinary abelian sheaf category on the actual open `U`. -/
abbrev abelianOpenSections {X : TopCat.{0}} (U : Opens X) :
    X.Sheaf AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (op U)

private abbrev openRepresenter {X : TopCat.{0}} (U : Opens X) : X.Sheaf AddCommGrpCat.{0} :=
  (integerSheafEquiv X).inverse.obj (sheaf (ULift.{0} ℤ) U)

local instance integerInverseAdditive (X : TopCat.{0}) :
    (liftedIntegerSheafEquivalence X).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

private def evaluationIntegerIso {X : TopCat.{0}} (U : Opens X) (F : X.Sheaf AddCommGrpCat.{0}) :
    (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) AddCommGrpCat).obj
      (((integerSheafEquiv X).functor.obj F).1.obj (op U)) ≅ (abelianOpenSections U).obj F := by
  change (liftedIntegerModuleEquivalence.{0}).inverse.obj
    ((liftedIntegerModuleEquivalence.{0}).functor.obj (F.1.obj (op U))) ≅ F.1.obj (op U)
  exact ((liftedIntegerModuleEquivalence.{0}).unitIso.app _).symm

private def openEvaluationEquiv {X : TopCat.{0}} (U : Opens X) (F : X.Sheaf AddCommGrpCat.{0}) :
    (openRepresenter U ⟶ F) ≃+ (abelianOpenSections U).obj F := by
  letI : (integerSheafEquiv X).symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  let e := openFreeEquiv ((integerSheafEquiv X).functor.obj F) U
  have h (x y : sheaf (ULift.{0} ℤ) U ⟶ (integerSheafEquiv X).functor.obj F) :
      e (x + y) = e x + e y := by
    simp only [e, openFreeEquiv_apply]
    rfl
  let b : (sheaf (ULift.{0} ℤ) U ⟶ (integerSheafEquiv X).functor.obj F) ≃+
      Sections ((integerSheafEquiv X).functor.obj F) U := ⟨e, h⟩
  exact ((((integerSheafEquiv X).symm.toAdjunction.homAddEquiv _ F).trans b).trans
    (evaluationIntegerIso U F).addCommGroupIsoToAddEquiv)

private def openEvaluationIso {X : TopCat.{0}} (U : Opens X) :
    preadditiveCoyoneda.obj (op (openRepresenter U)) ≅ abelianOpenSections U :=
  NatIso.ofComponents (fun F ↦ (openEvaluationEquiv U F).toAddCommGrpIso) (fun {F G} g ↦ by
    ext f
    change openRepresenter U ⟶ F at f
    change openEvaluationEquiv U G (f ≫ g) = (abelianOpenSections U).map g (openEvaluationEquiv U F f)
    dsimp only [openEvaluationEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
      AddEquiv.coe_mk, Equiv.toFun_as_coe]
    rw [Adjunction.homEquiv_naturality_right, openFreeEquiv_natural]
    exact ConcreteCategory.congr_hom
      ((liftedIntegerModuleEquivalence.{0}).unitIso.inv.naturality (g.1.app (op U))) _)

/-- Over the whole space the locally constant coefficient and the stock
constant integer sheaf represent the same global-section functor. -/
def ordinaryIntegerCoefficientIso (X : TopCat.{0}) :
    (liftedIntegerSheafEquivalence X).inverse.obj (sheaf (ULift.{0} ℤ) ⊤) ≅ ordinaryCoefficient X :=
  (preadditiveCoyoneda.preimageIso
    (ordinaryEvaluationIso X ≪≫ (openEvaluationIso (X := X) ⊤).symm)).unop

instance abelianOpenSections_additive {X : TopCat.{0}} (U : Opens X) :
    (abelianOpenSections U).Additive :=
  Functor.additive_of_iso (openEvaluationIso U)

private def mappedExtensionDegreeOne {C : Type*} [Category C] [Abelian C]
    (F : C ⥤ AddCommGrpCat.{0}) [F.Additive] (K : CochainComplex C ℕ) :
    ((F.mapHomologicalComplex (up ℤ)).obj (K.extend embeddingUpNat)).homology 1 ≅
      ((F.mapHomologicalComplex (up ℕ)).obj K).homology 1 := by
  let e := embeddingUpNat
  let KN := (F.mapHomologicalComplex (up ℕ)).obj K
  let KZ := (F.mapHomologicalComplex (up ℤ)).obj (K.extend e)
  let h0 : e.f 0 = (0 : ℤ) := rfl
  let h1 : e.f 1 = (1 : ℤ) := rfl
  let h2 : e.f 2 = (2 : ℤ) := rfl
  have hs : KZ.sc' 0 1 2 ≅ KN.sc' 0 1 2 :=
    ShortComplex.isoMk (F.mapIso (K.extendXIso e h0)) (F.mapIso (K.extendXIso e h1))
      (F.mapIso (K.extendXIso e h2))
      (by
        change F.map (K.extendXIso e h0).hom ≫ F.map (K.d 0 1) =
          F.map ((K.extend e).d 0 1) ≫ F.map (K.extendXIso e h1).hom
        rw [← F.map_comp, ← F.map_comp, K.extend_d_eq e h0 h1]
        simp)
      (by
        change F.map (K.extendXIso e h1).hom ≫ F.map (K.d 1 2) =
          F.map ((K.extend e).d 1 2) ≫ F.map (K.extendXIso e h2).hom
        rw [← F.map_comp, ← F.map_comp, K.extend_d_eq e h1 h2]
        simp)
  let hz := KZ.isoSc' (i := 0) (j := 1) (k := 2)
    (by rw [CochainComplex.prev]; norm_num) (by rw [CochainComplex.next]; norm_num)
  let hn := KN.isoSc' (i := 0) (j := 1) (k := 2)
    (CochainComplex.prev_nat_succ 0) (CochainComplex.next ℕ 1)
  exact (ShortComplex.homologyFunctor _).mapIso (hz ≪≫ hs ≪≫ hn.symm)

/-- The abelian stage resolution in its original cohomological shift. -/
abbrev shiftedCubicalResolution (n : ℕ) (resolution : InjectiveResolution (cubicalCoefficient (n + 1))) :
    CochainComplex ((CubeSpace (n + 1)).Sheaf AddCommGrpCat.{0}) ℤ :=
  (resolution.cocomplex.extend embeddingUpNat)⟦(n : ℤ) + 1⟧

/-- Evaluate the original shifted stage resolution on an open of the cube. -/
abbrev shiftedCubicalSections (n : ℕ) (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
    (U : Opens (CubeSpace (n + 1))) : CochainComplex AddCommGrpCat.{0} ℤ :=
  ((abelianOpenSections U).mapHomologicalComplex (up ℤ)).obj (shiftedCubicalResolution n resolution)

/-- The literal section complex of the shifted stage, evaluated at the preimage of an ambient open. -/
abbrev shiftedStageSections (n : ℕ) (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
    (V : Opens (HilbertCube × unitInterval)) : CochainComplex AddCommGrpCat.{0} ℤ :=
  shiftedCubicalSections n resolution (Opens.comap (cubicalStage n) V)

private def shiftedSectionComparison (n : ℕ) (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
    (U : Opens (CubeSpace (n + 1))) :
    (((abelianOpenSections U).mapHomologicalComplex (up ℤ)).obj
      (shiftedCubicalResolution n resolution)).homology (-(n : ℤ)) ≅
      (((abelianOpenSections U).mapHomologicalComplex (up ℕ)).obj resolution.cocomplex).homology 1 := by
  let F := abelianOpenSections U
  letI : F.Additive := abelianOpenSections_additive U
  let K := resolution.cocomplex.extend embeddingUpNat
  let T := F.mapHomologicalComplex (up ℤ)
  exact (homologyFunctor _ _ (-(n : ℤ))).mapIso ((F.mapCochainComplexShiftIso ((n : ℤ) + 1)).app K) ≪≫
    (CochainComplex.ShiftSequence.shiftIso AddCommGrpCat ((n : ℤ) + 1) (-(n : ℤ)) 1 (by omega)).app (T.obj K) ≪≫
      mappedExtensionDegreeOne F resolution.cocomplex

/-- Transport the interval boundary class to the literal section homology of
any injective resolution of the supported abelian coefficient on this stage. -/
def lastBoxShiftedClass {n : ℕ} (J : Fin n → BasicUnitInterval)
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1)
    (resolution : InjectiveResolution (cubicalCoefficient (n + 1))) :
    (((abelianOpenSections (lastBox J)).mapHomologicalComplex (up ℤ)).obj
      (shiftedCubicalResolution n resolution)).homology (-(n : ℤ)) := by
  let F := (integerSheafEquiv (CubeSpace (n + 1))).inverse
  letI : HasExt.{1} ((CubeSpace (n + 1)).Sheaf (ModuleCat.{0} (ULift.{0} ℤ))) :=
    moduleSheafHasExt (CubeSpace (n + 1)) _
  letI : HasExt.{1} ((CubeSpace (n + 1)).Sheaf AddCommGrpCat.{0}) :=
    abelianSheafHasExt (CubeSpace (n + 1))
  letI : (abelianOpenSections (lastBox J)).Additive := abelianOpenSections_additive (lastBox J)
  let b := relativeBoundaryClass (ULift.{0} ℤ) (cubeInterior (n + 1)) (lastBox J)
    (lastBoxBoundarySection J (ULift.{0} ℤ) hJ)
  letI : F.Additive := Functor.additive_of_preserves_binary_products _
  let c := Functor.mapExtAddHom.{1, 1} F (sheaf (ULift.{0} ℤ) (lastBox J))
    (sheaf (ULift.{0} ℤ) (cubeInterior (n + 1))) 1 b
  exact (shiftedSectionComparison n resolution (lastBox J)).addCommGroupIsoToAddEquiv.symm
    (resolutionHomologyEquiv (openEvaluationIso (lastBox J)) resolution 1 c)

theorem lastBoxShiftedClass_ne_zero {n : ℕ} (J : Fin n → BasicUnitInterval)
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1) (a : UnitCube n)
    (ha : ∀ i, a i ∈ (J i).set) (resolution : InjectiveResolution (cubicalCoefficient (n + 1))) :
    lastBoxShiftedClass J hJ resolution ≠ 0 := by
  let F := (integerSheafEquiv (CubeSpace (n + 1))).inverse
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : HasExt.{1} ((CubeSpace (n + 1)).Sheaf (ModuleCat.{0} (ULift.{0} ℤ))) :=
    moduleSheafHasExt (CubeSpace (n + 1)) _
  let : HasExt.{1} ((CubeSpace (n + 1)).Sheaf AddCommGrpCat.{0}) :=
    abelianSheafHasExt (CubeSpace (n + 1))
  let : (abelianOpenSections (lastBox J)).Additive := abelianOpenSections_additive (lastBox J)
  let h := (resolutionHomologyEquiv (openEvaluationIso (lastBox J)) resolution 1).trans
    (shiftedSectionComparison n resolution (lastBox J)).addCommGroupIsoToAddEquiv.symm
  let b := relativeBoundaryClass (ULift.{0} ℤ) (cubeInterior (n + 1)) (lastBox J)
    (lastBoxBoundarySection J (ULift.{0} ℤ) hJ)
  let f := Functor.mapExtAddHom.{1, 1} F (sheaf (ULift.{0} ℤ) (lastBox J))
    (sheaf (ULift.{0} ℤ) (cubeInterior (n + 1))) 1
  intro hz
  have hzero : h (f b) = h (f 0) := by
    rw [map_zero, map_zero]
    exact hz
  exact lastBoxBoundaryClass_ne_zero J (ULift.{0} ℤ) hJ a ha
    ((Functor.mapExt_bijective_of_preservesInjectiveObjects.{1, 1} F _ _ 1).injective
      (h.injective hzero))

/-- For a surviving stage with one free interval, the original shifted
supported coefficient has a nonzero class in degree `-n` on the preimage
of the chosen ambient box. -/
theorem exists_nonzero_shiftedStageSections {n : ℕ} (J : Fin n → BasicUnitInterval)
    (hJ : ∀ i t, t ∈ (J i).set → t ≠ 0 ∧ t ≠ 1) (a : UnitCube n)
    (ha : ∀ i, a i ∈ (J i).set) (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
    {ε : ℝ} (hε : stageHeight n < ε) :
    ∃ c : (shiftedStageSections n resolution (boxStrip J ε)).homology (-(n : ℤ)), c ≠ 0 := by
  have h : Opens.comap (cubicalStage n) (boxStrip J ε) = lastBox J := by
    rw [cubicalStage_preimage_box J ε (Nat.le_succ n)]
    simp only [hε, ite_true]
  let P (U : Opens (CubeSpace (n + 1))) :=
    ∃ c : (((abelianOpenSections U).mapHomologicalComplex (up ℤ)).obj
      (shiftedCubicalResolution n resolution)).homology (-(n : ℤ)), c ≠ 0
  change P (Opens.comap (cubicalStage n) (boxStrip J ε))
  rw [h]
  exact ⟨lastBoxShiftedClass J hJ resolution, lastBoxShiftedClass_ne_zero J hJ a ha resolution⟩

/-- Empty preimages give acyclic section complexes, in every shifted degree. -/
theorem shiftedStageSections_acyclic_of_empty {n : ℕ}
    (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
    {V : Opens (HilbertCube × unitInterval)}
    (hV : Opens.comap (cubicalStage n) V = ⊥) :
    (shiftedStageSections n resolution V).Acyclic := by
  intro d
  apply ExactAt.of_isZero
  let F := (shiftedCubicalResolution n resolution).X d
  change CategoryTheory.Limits.IsZero (F.1.obj (op (Opens.comap (cubicalStage n) V)))
  exact (CategoryTheory.Limits.isZero_zero _).of_iso
    ((TopCat.Sheaf.isTerminalOfEqEmpty F hV).uniqueUpToIso
      (CategoryTheory.Limits.isZero_zero _).isTerminal)

/-- Stages discarded by narrowing the strip contribute zero in every degree. -/
theorem shiftedStageSections_acyclic_reciprocal_strip {n N : ℕ}
    (resolution : InjectiveResolution (cubicalCoefficient (n + 1))) (h : n < N) :
    (shiftedStageSections n resolution (heightStrip (1 / (N + 1 : ℝ)))).Acyclic := by
  apply shiftedStageSections_acyclic_of_empty resolution
  simp only [cubicalStage_preimage_reciprocal_strip, not_le_of_gt h, ite_false]

/-- Stages smaller than the controlled prefix contribute zero on the cofinal boxes. -/
theorem shiftedStageSections_acyclic_small_dimension {m n : ℕ} (J : Fin m → BasicUnitInterval)
    (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
    {ε : ℝ} (hε : ε < 1 / (m + 1 : ℝ)) (hn : n + 1 < m) :
    (shiftedStageSections n resolution (boxStrip J ε)).Acyclic :=
  shiftedStageSections_acyclic_of_empty resolution (cubicalStage_preimage_box_of_small_dimension J hε hn)

/-- The unit section of the locally constant integer coefficient on its support open. -/
def ordinaryLocallyConstantUnit{X : TopCat.{0}} (U : Opens X) :
    (abelianOpenSections U).obj ((liftedIntegerSheafEquivalence X).inverse.obj (sheaf (ULift.{0} ℤ) U)) := by
  exact unitSection (ULift.{0} ℤ) U

set_option backward.isDefEq.respectTransparency false in
private theorem openEvaluationEquiv_id_unit {X : TopCat.{0}} (U : Opens X) :
    openEvaluationEquiv U (openRepresenter U) (𝟙 _) = ordinaryLocallyConstantUnit U := by
  let E := liftedIntegerModuleEquivalence.{0}
  let M := (sheaf (ULift.{0} ℤ) U).obj.obj (op U)
  let adj := E.symm.toAdjunction
  have h := adj.left_triangle_components M
  let ES := integerSheafEquiv X
  let adjS := ES.symm.toAdjunction
  let : ES.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  have hu : adjS.homAddEquiv (sheaf (ULift.{0} ℤ) U) (openRepresenter U) (𝟙 _) =
      adjS.unit.app (sheaf (ULift.{0} ℤ) U) := by
    change adjS.homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  change (evaluationIntegerIso U (openRepresenter U)).addCommGroupIsoToAddEquiv
    (openFreeEquiv _ U (adjS.homAddEquiv _ _ (𝟙 _))) = _
  rw [hu, openFreeEquiv_apply]
  change ConcreteCategory.hom (adj.counit.app (E.inverse.obj M))
      (ConcreteCategory.hom (E.inverse.map (adj.unit.app M)) (unitSection (ULift.{0} ℤ) U)) = _
  exact ConcreteCategory.congr_hom h _

private theorem ordinaryIntegerCoefficientIso_eval (X : TopCat.{0})
    (F : X.Sheaf AddCommGrpCat.{0}) (g : ordinaryCoefficient X ⟶ F) :
    openEvaluationEquiv ⊤ F ((ordinaryIntegerCoefficientIso X).hom ≫ g) =
      ordinaryEvaluation X F g := by
  let ρ := ordinaryEvaluationIso X ≪≫ (openEvaluationIso (X := X) ⊤).symm
  have h : preadditiveCoyoneda.map (ordinaryIntegerCoefficientIso X).hom.op = ρ.hom :=
    Functor.map_preimage _ _
  let B : AddCommGrpCat.{0} := (preadditiveCoyoneda.obj (op (ordinaryCoefficient X))).obj F
  let C : AddCommGrpCat.{0} := (preadditiveCoyoneda.obj (op (openRepresenter (X := X) ⊤))).obj F
  have ht : (preadditiveCoyoneda.map (ordinaryIntegerCoefficientIso X).hom.op).app F = ρ.hom.app F :=
    congrArg (fun t ↦ t.app F) h
  have hF := ConcreteCategory.congr_hom (C := AddCommGrpCat.{0}) (X := B) (Y := C) ht g
  change (ordinaryIntegerCoefficientIso X).hom ≫ g =
    (openEvaluationEquiv ⊤ F).symm (ordinaryEvaluation X F g) at hF
  rw [hF, AddEquiv.apply_symm_apply]

private theorem openEvaluationEquiv_apply_unit {X : TopCat.{0}} (U : Opens X)
    (F : X.Sheaf AddCommGrpCat.{0}) (f : openRepresenter U ⟶ F) :
    openEvaluationEquiv U F f = f.hom.app (op U) (ordinaryLocallyConstantUnit U) := by
  have h := ConcreteCategory.congr_hom ((openEvaluationIso U).hom.naturality f)
    (𝟙 (openRepresenter U))
  change openEvaluationEquiv U F (𝟙 _ ≫ f) =
    f.hom.app (op U) (openEvaluationEquiv U (openRepresenter U) (𝟙 _)) at h
  simpa only [openEvaluationEquiv_id_unit, Category.id_comp] using h

/-- The canonical stock coefficient isomorphism compares evaluation on the
original global unit with evaluation on the stock global generator. -/
theorem ordinaryIntegerCoefficientIso_evaluate (X : TopCat.{0})
    (F : X.Sheaf AddCommGrpCat.{0}) (g : ordinaryCoefficient X ⟶ F) :
    ((ordinaryIntegerCoefficientIso X).hom ≫ g).hom.app (op ⊤) (ordinaryLocallyConstantUnit ⊤) =
      ordinaryEvaluation X F g := by
  rw [← openEvaluationEquiv_apply_unit (X := X) ⊤ F]
  exact ordinaryIntegerCoefficientIso_eval X F g

end ResolutionSections

end HigherToposTheory.DerivedProperBaseChange

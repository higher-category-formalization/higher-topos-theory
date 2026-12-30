module

public import HigherToposTheory.Chapter7.GlobalSectionEvaluation
public import HigherToposTheory.Chapter7.InjectiveResolutionHomologyNaturality
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Cohomology of the actual global-section complex of an injective resolution

For every chosen stock injective resolution of a module-valued sheaf, its
actual scalar-linear Ext cohomology is computed by the homology of the
literal complex of global sections of that resolution, with underlying
additive groups. The ordinary abelian sheaf comparison is the same construction
using the constant integer coefficient. No replacement of the original
resolution or choice of a new differential is needed.

This is a chain-level prerequisite for the Borel–Moore homology convention
preceding HTT Counterexample 6.5.4.8, printed pp. 685–686.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopCat TopologicalSpace Opposite

namespace HigherToposTheory.ResolutionGlobalSections

universe u v w

section Generic

variable {C : Type*} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A Y : C} {G : C ⥤ AddCommGrpCat.{v}} [G.Additive]

/-- The actual Hom complex of the injective resolution is isomorphic to
its image under any additive functor represented by the given evaluation
isomorphism. -/
def resolutionComplexIso (e : preadditiveCoyoneda.obj (op A) ≅ G)
    (I : InjectiveResolution Y) : homResolution A I ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) :=
  (NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).app I.cocomplex

/-- The Ext computation with the actual represented additive functor. -/
def resolutionHomologyEquiv (e : preadditiveCoyoneda.obj (op A) ≅ G)
    (I : InjectiveResolution Y) (n : ℕ) : Ext.{w} A Y n ≃+
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :=
  (homologyExtEquiv A I n).symm.trans
    (((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n).mapIso
      (resolutionComplexIso e I)).addCommGroupIsoToAddEquiv)

/-- A cocycle morphism is an element of the literal kernel of the outgoing
Hom-complex differential. -/
def homResolution_cycle (I : InjectiveResolution Y) (n : ℕ)
    (f : A ⟶ I.cocomplex.X n) (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    ((homResolution A I).sc n).g.hom.ker :=
  ⟨f, by
    change f ≫ I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0
    rw [CochainComplex.next]
    exact hf⟩

omit [HasExt.{w} C] in
@[simp] theorem homResolution_cycle_val (I : InjectiveResolution Y) (n : ℕ)
    (f : A ⟶ I.cocomplex.X n) (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (homResolution_cycle I n f hf).val = f := by
  rfl

/-- A literal cocycle represents precisely its image under the original
represented-functor comparison. -/
theorem resolutionHomologyEquiv_extMk (e : preadditiveCoyoneda.obj (op A) ≅ G)
    (I : InjectiveResolution Y) (n : ℕ) (f : A ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    resolutionHomologyEquiv e I n (I.extMk f (n + 1) rfl hf) =
      cycleClass ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) n
        (cycleRepMap (resolutionComplexIso e I).hom n (homResolution_cycle I n f hf)) := by
  let z := homResolution_cycle I n f hf
  have h : homologyExtEquiv A I n (cycleClass (homResolution A I) n z) =
      I.extMk f (n + 1) rfl hf := homologyExtEquiv_cycleClass A I n z
  change ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n).mapIso
    (resolutionComplexIso e I)).hom
      ((homologyExtEquiv A I n).symm (I.extMk f (n + 1) rfl hf)) = _
  rw [← h, AddEquiv.symm_apply_apply]
  exact cycleClass_naturality (resolutionComplexIso e I).hom n z

/-- The comparison is natural for an actual map of injective resolutions
extending a morphism of the resolved objects. -/
theorem resolutionHomologyEquiv_natural (e : preadditiveCoyoneda.obj (op A) ≅ G)
    {Y' : C} {I : InjectiveResolution Y} {J : InjectiveResolution Y'} {g : Y ⟶ Y'}
    (φ : InjectiveResolution.Hom I J g) (n : ℕ) (x : Ext.{w} A Y n) :
    HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n
      (resolutionHomologyEquiv e I n x) =
    resolutionHomologyEquiv e J n (x.comp (Ext.mk₀ g) (add_zero n)) := by
  let z := (homologyExtEquiv A I n).symm x
  have h := homologyExtEquiv_naturality A φ n z
  have hz : (homologyExtEquiv A J n).symm (x.comp (Ext.mk₀ g) (add_zero n)) =
      HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (op A)).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)
        n z := by
    apply (homologyExtEquiv A J n).injective
    rw [AddEquiv.apply_symm_apply, h]
    simp [z]
  change HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n
      (HomologicalComplex.homologyMap (resolutionComplexIso e I).hom n z) =
    HomologicalComplex.homologyMap (resolutionComplexIso e J).hom n
      ((homologyExtEquiv A J n).symm (x.comp (Ext.mk₀ g) (add_zero n)))
  rw [hz, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp]
  have hnat : (resolutionComplexIso e I).hom ≫
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom =
        ((preadditiveCoyoneda.obj (op A)).mapHomologicalComplex (ComplexShape.up ℕ)).map
          φ.hom ≫ (resolutionComplexIso e J).hom :=
    ((NatIso.mapHomologicalComplex e (ComplexShape.up ℕ)).hom.naturality φ.hom).symm
  rw [hnat]

end Generic

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- The original scalar coefficient Ext cohomology group. -/
abbrev scalarCohomology (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) : Type u :=
  Ext.{u} (scalarCoefficient X R) F n

/-- The actual cochain complex obtained by taking sections of the original
module-valued injective resolution and forgetting the scalar structures. -/
abbrev scalarSectionComplex {F : X.Sheaf (ModuleCat.{u} R)} (I : InjectiveResolution F) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  ((scalarGlobalSections X R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- The original complex of global sections of an abelian injective resolution. -/
abbrev ordinarySectionComplex {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  ((ordinaryGlobalSections X).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- Evaluation at the scalar unit identifies the original Hom complex
of the coefficient with the literal complex of global sections. -/
def scalarResolutionComplexIso {F : X.Sheaf (ModuleCat.{u} R)} (I : InjectiveResolution F) :
    homResolution (scalarCoefficient X R) I ≅ scalarSectionComplex X R I :=
  resolutionComplexIso (scalarEvaluationIso X R) I

/-- The corresponding actual isomorphism of complexes for integer coefficients. -/
def ordinaryResolutionComplexIso {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) :
    homResolution (ordinaryCoefficient X) I ≅ ordinarySectionComplex X I :=
  resolutionComplexIso (ordinaryEvaluationIso X) I

/-- Scalar Ext cohomology is the homology of the actual resolution's global-section complex. -/
def scalarResolutionEquiv {F : X.Sheaf (ModuleCat.{u} R)} (I : InjectiveResolution F) (n : ℕ) :
    scalarCohomology X R F n ≃+ (scalarSectionComplex X R I).homology n :=
  resolutionHomologyEquiv (scalarEvaluationIso X R) I n

/-- Stock ordinary H is the homology of the actual abelian resolution's global-section complex. -/
def ordinaryResolutionEquiv {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) (n : ℕ) :
    CategoryTheory.Sheaf.H F n ≃+ (ordinarySectionComplex X I).homology n :=
  resolutionHomologyEquiv (ordinaryEvaluationIso X) I n

/-- On degree `n` cochains the isomorphism is literal evaluation at the scalar unit. -/
@[simp] theorem scalarResolutionComplexIso_hom_f_apply {F : X.Sheaf (ModuleCat.{u} R)}
    (I : InjectiveResolution F) (n : ℕ) (f : scalarCoefficient X R ⟶ I.cocomplex.X n) :
    (scalarResolutionComplexIso X R I).hom.f n f = scalarEvaluation X R _ f := by
  rfl

/-- On degree `n` cochains the ordinary isomorphism evaluates at the integer unit. -/
@[simp] theorem ordinaryResolutionComplexIso_hom_f_apply {F : X.Sheaf AddCommGrpCat.{u}}
    (I : InjectiveResolution F) (n : ℕ) (f : ordinaryCoefficient X ⟶ I.cocomplex.X n) :
    (ordinaryResolutionComplexIso X I).hom.f n f = ordinaryEvaluation X _ f := by
  rfl

/-- The scalar comparison takes an original Ext cocycle to the actual
global-section cycle class under scalar evaluation. -/
theorem scalarResolutionEquiv_extMk {F : X.Sheaf (ModuleCat.{u} R)}
    (I : InjectiveResolution F) (n : ℕ) (f : scalarCoefficient X R ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    scalarResolutionEquiv X R I n (I.extMk f (n + 1) rfl hf) =
      cycleClass (scalarSectionComplex X R I) n
        (cycleRepMap (scalarResolutionComplexIso X R I).hom n (homResolution_cycle I n f hf)) :=
  resolutionHomologyEquiv_extMk (scalarEvaluationIso X R) I n f hf

/-- The ordinary comparison takes an original Ext cocycle to the actual
global-section cycle class under integer evaluation. -/
theorem ordinaryResolutionEquiv_extMk {F : X.Sheaf AddCommGrpCat.{u}}
    (I : InjectiveResolution F) (n : ℕ) (f : ordinaryCoefficient X ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    ordinaryResolutionEquiv X I n (I.extMk f (n + 1) rfl hf) =
      cycleClass (ordinarySectionComplex X I) n
        (cycleRepMap (ordinaryResolutionComplexIso X I).hom n (homResolution_cycle I n f hf)) :=
  resolutionHomologyEquiv_extMk (ordinaryEvaluationIso X) I n f hf

/-- Scalar cohomology comparison commutes with the original global-sections
map of an injective resolution morphism. -/
theorem scalarResolutionEquiv_natural {F G : X.Sheaf (ModuleCat.{u} R)}
    {I : InjectiveResolution F} {J : InjectiveResolution G} {g : F ⟶ G}
    (φ : InjectiveResolution.Hom I J g) (n : ℕ) (x : scalarCohomology X R F n) :
    HomologicalComplex.homologyMap
      ((scalarGlobalSections X R).mapHomologicalComplex (ComplexShape.up ℕ) |>.map φ.hom) n
      (scalarResolutionEquiv X R I n x) =
    scalarResolutionEquiv X R J n (x.comp (Ext.mk₀ g) (add_zero n)) :=
  resolutionHomologyEquiv_natural (scalarEvaluationIso X R) φ n x

/-- Ordinary sheaf cohomology comparison commutes with the original
global-sections map of an injective resolution morphism. -/
theorem ordinaryResolutionEquiv_natural {F G : X.Sheaf AddCommGrpCat.{u}}
    {I : InjectiveResolution F} {J : InjectiveResolution G} {g : F ⟶ G}
    (φ : InjectiveResolution.Hom I J g) (n : ℕ) (x : CategoryTheory.Sheaf.H F n) :
    HomologicalComplex.homologyMap
      ((ordinaryGlobalSections X).mapHomologicalComplex (ComplexShape.up ℕ) |>.map φ.hom) n
      (ordinaryResolutionEquiv X I n x) =
    ordinaryResolutionEquiv X J n (CategoryTheory.Sheaf.H.map g n x) :=
  resolutionHomologyEquiv_natural (ordinaryEvaluationIso X) φ n x

end HigherToposTheory.ResolutionGlobalSections

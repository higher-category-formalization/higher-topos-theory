module

public import HigherToposTheory.Chapter7.ExtComparisonAcyclic
public import HigherToposTheory.Chapter7.FlasqueAcyclicity
public import HigherToposTheory.Chapter7.ModuleSheafForgetScalars
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution

/-!
# Scalar-linear and ordinary sheaf cohomology

For a sheaf of modules over a commutative ring, sheaf cohomology with the
constant scalar coefficient agrees naturally with ordinary abelian sheaf
cohomology of the underlying sheaf. The comparison uses the actual scalar-unit
map from the constant integer coefficient and the actual forgetting functor.
It holds in positive characteristic as well: injective module sheaves are
flasque, forgetting scalars preserves this property, and ordinary flasque
sheaves are acyclic. The argument compares the stock Ext groups in every
degree by dimension shifting, including the degree-zero comparison.

This is an ordinary cohomology prerequisite to HTT Counterexample 6.5.4.8.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopCat TopologicalSpace Opposite

namespace HigherToposTheory.FlasqueCohomology

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- The Ext cohomology of the original scalar coefficient in module-valued sheaves. -/
abbrev moduleH (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) : Type u :=
  Ext.{u} (moduleCoefficient X R) F n

/-- The original induced map on scalar-linear Ext cohomology. -/
abbrev moduleHMap {F G : X.Sheaf (ModuleCat.{u} R)} (f : F ⟶ G) (n : ℕ) :
    moduleH F n →+ moduleH G n :=
  (Ext.mk₀ f).postcomp (moduleCoefficient X R) (add_zero n)

/-- Scalar forgetting sends every injective sheaf to an ordinary acyclic sheaf.
The proof uses flasqueness; no preservation of injectivity is required. -/
theorem forgottenInjective_acyclic (I : X.Sheaf (ModuleCat.{u} R)) [Injective I] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H ((forgetScalars X R).obj I) (n + 1)) := by
  let : TopCat.Sheaf.IsFlasque I := moduleInjective_isFlasque I
  let : TopCat.Sheaf.IsFlasque ((forgetScalars X R).obj I) :=
    (forgetScalars_isFlasque_iff X R I).2 inferInstance
  exact abelianFlasque_acyclic _ n

/-- The comparison homomorphism in each degree induced by scalar forgetting
and precomposition with the original scalar-unit coefficient map. -/
def cohomologyComparisonMap (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    moduleH F n →+ CategoryTheory.Sheaf.H ((forgetScalars X R).obj F) n :=
  extComparison (forgetScalars X R) (coefficientMap X R) F n

/-- In degree zero the comparison is the original Hom comparison. -/
@[simp] theorem cohomologyComparisonMap_mk₀ (F : X.Sheaf (ModuleCat.{u} R))
    (f : moduleCoefficient X R ⟶ F) :
    cohomologyComparisonMap F 0 (Ext.mk₀ f) =
      Ext.mk₀ (homComparison X R F f) :=
  extComparison_mk₀ (forgetScalars X R) (coefficientMap X R) f

/-- The actual cohomology comparison is bijective in all degrees. -/
theorem cohomologyComparisonMap_bijective (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    Function.Bijective (cohomologyComparisonMap F n) := by
  apply extComparison_bijective
  · intro G
    exact homComparison_bijective X R G
  · intro I hI m
    let : Injective I := hI
    exact forgottenInjective_acyclic I m

/-- The scalar-linear Ext and ordinary sheaf cohomology groups are naturally
isomorphic as additive groups, with the original comparison as forward map. -/
def cohomologyComparison (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    moduleH F n ≃+ CategoryTheory.Sheaf.H ((forgetScalars X R).obj F) n :=
  AddEquiv.ofBijective (cohomologyComparisonMap F n) (cohomologyComparisonMap_bijective F n)

/-- Naturality for the original morphisms of module-valued sheaves and the
induced cohomology maps. -/
theorem cohomologyComparisonMap_natural {F G : X.Sheaf (ModuleCat.{u} R)}
    (f : F ⟶ G) (n : ℕ) (x : moduleH F n) :
    cohomologyComparisonMap G n (moduleHMap f n x) =
      CategoryTheory.Sheaf.H.map ((forgetScalars X R).map f) n (cohomologyComparisonMap F n x) := by
  change extComparison (forgetScalars X R) (coefficientMap X R) G n
      (x.comp (Ext.mk₀ f) (add_zero n)) =
    (extComparison (forgetScalars X R) (coefficientMap X R) F n x).comp
      (Ext.mk₀ ((forgetScalars X R).map f)) (add_zero n)
  rw [extComparison_comp, Ext.mapExactFunctor_mk₀]

/-- The comparison preserves the actual connecting homomorphism of a short
exact sequence. Thus it can be used to transport the original cohomology
exact sequence without changing its boundary map. -/
theorem cohomologyComparisonMap_delta
    {S : ShortComplex (X.Sheaf (ModuleCat.{u} R))} (hS : S.ShortExact) (n : ℕ)
    (x : moduleH S.X₃ n) :
    cohomologyComparisonMap S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      CategoryTheory.Sheaf.H.δ (hS.map_of_exact (forgetScalars X R)) n (n + 1) rfl
        (cohomologyComparisonMap S.X₃ n x) := by
  change extComparison (forgetScalars X R) (coefficientMap X R) S.X₁ (n + 1)
      (x.comp hS.extClass rfl) =
    (extComparison (forgetScalars X R) (coefficientMap X R) S.X₃ n x).comp
      (hS.map_of_exact (forgetScalars X R)).extClass rfl
  rw [extComparison_comp, Ext.mapExactFunctor_extClass]

/-- The comparison gives a natural isomorphism of the two original Ext-based
cohomology functors to abelian groups. -/
def cohomologyComparisonNaturalIso (X : TopCat.{u}) (R : Type u) [CommRing R] (n : ℕ) :
    extFunctorObj (moduleCoefficient X R) n ≅
      forgetScalars X R ⋙ CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) n :=
  NatIso.ofComponents (fun F ↦ (cohomologyComparison F n).toAddCommGrpIso) (fun f ↦ by
    ext x
    exact cohomologyComparisonMap_natural f n x)

/-- Every actual term of an injective resolution remains flasque after
forgetting the scalar action. -/
theorem forgottenResolution_isFlasque {F : X.Sheaf (ModuleCat.{u} R)}
    (I : InjectiveResolution F) (i : ℕ) :
    TopCat.Sheaf.IsFlasque ((forgetScalars X R).obj (I.cocomplex.X i)) :=
  (forgetScalars_isFlasque_iff X R _).2 (moduleInjective_isFlasque _)

/-- The actual forgotten resolution map is still a quasi-isomorphism. -/
theorem forgottenResolution_quasiIso {F : X.Sheaf (ModuleCat.{u} R)}
    (I : InjectiveResolution F) :
    QuasiIso (((forgetScalars X R).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) :=
  inferInstance

/-- All actual terms of a forgotten injective resolution are acyclic for
ordinary positive-degree sheaf cohomology. -/
theorem forgottenResolution_acyclic {F : X.Sheaf (ModuleCat.{u} R)}
    (I : InjectiveResolution F) (i n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H ((forgetScalars X R).obj (I.cocomplex.X i)) (n + 1)) :=
  forgottenInjective_acyclic _ n

end HigherToposTheory.FlasqueCohomology

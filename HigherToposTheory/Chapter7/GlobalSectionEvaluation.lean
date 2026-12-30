module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Evaluation on constant coefficients and global sections

The actual global sections of a module-valued or an ordinary abelian sheaf
are represented by its corresponding constant coefficient. These natural
additive comparisons evaluate the original coefficient morphism at the
scalar or integer unit. They will identify the original Hom complex of
an injective resolution with its literal global-section complex, as needed
for the cohomology convention preceding HTT Counterexample 6.5.4.8.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

namespace HigherToposTheory.ResolutionGlobalSections

universe u

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- The constant scalar coefficient on the actual open-cover site. -/
abbrev scalarCoefficient : X.Sheaf (ModuleCat.{u} R) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The constant integer coefficient in the stock definition of ordinary sheaf cohomology. -/
abbrev ordinaryCoefficient : X.Sheaf AddCommGrpCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Global sections of the actual module sheaf, retaining its underlying additive group. -/
abbrev scalarGlobalSections : X.Sheaf (ModuleCat.{u} R) ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (op ⊤) ⋙
    forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

/-- Global sections of the original ordinary abelian sheaf. -/
abbrev ordinaryGlobalSections : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op ⊤)

/-- Evaluation of a scalar coefficient morphism at the global unit. -/
def scalarEvaluation (F : X.Sheaf (ModuleCat.{u} R)) :
    (scalarCoefficient X R ⟶ F) ≃+ (scalarGlobalSections X R).obj F :=
  ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} R)
    (isTerminalTop (α := Opens X))).homAddEquiv _ F).trans
    (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R R _).toAddEquiv)

/-- Evaluation at the integer generator of the original ordinary coefficient. -/
def ordinaryEvaluation (F : X.Sheaf AddCommGrpCat.{u}) :
    (ordinaryCoefficient X ⟶ F) ≃+ (ordinaryGlobalSections X).obj F :=
  ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    (isTerminalTop (α := Opens X))).homAddEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

@[simp] theorem scalarEvaluation_apply (F : X.Sheaf (ModuleCat.{u} R))
    (f : scalarCoefficient X R ⟶ F) :
    scalarEvaluation X R F f =
      ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} R)
        (isTerminalTop (α := Opens X))).homEquiv _ F f) (1 : R) := by
  rfl

@[simp] theorem ordinaryEvaluation_apply (F : X.Sheaf AddCommGrpCat.{u})
    (f : ordinaryCoefficient X ⟶ F) :
    ordinaryEvaluation X F f =
      ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
        (isTerminalTop (α := Opens X))).homEquiv _ F f) (⟨1⟩ : ULift.{u} ℤ) := by
  rfl

/-- Evaluation commutes with the actual map on global sections. -/
theorem scalarEvaluation_natural {F G : X.Sheaf (ModuleCat.{u} R)}
    (f : scalarCoefficient X R ⟶ F) (g : F ⟶ G) :
    scalarEvaluation X R G (f ≫ g) = (scalarGlobalSections X R).map g (scalarEvaluation X R F f) := by
  rw [scalarEvaluation_apply, scalarEvaluation_apply, Adjunction.homEquiv_naturality_right]
  rfl

/-- Evaluation of the original integer coefficient is natural on sheaf morphisms. -/
theorem ordinaryEvaluation_natural {F G : X.Sheaf AddCommGrpCat.{u}}
    (f : ordinaryCoefficient X ⟶ F) (g : F ⟶ G) :
    ordinaryEvaluation X G (f ≫ g) = (ordinaryGlobalSections X).map g (ordinaryEvaluation X F f) := by
  rw [ordinaryEvaluation_apply, ordinaryEvaluation_apply, Adjunction.homEquiv_naturality_right]
  rfl

/-- The additive Hom-from-scalar-coefficient functor identifies with actual global sections. -/
def scalarEvaluationIso : preadditiveCoyoneda.obj (op (scalarCoefficient X R)) ≅
    scalarGlobalSections X R :=
  NatIso.ofComponents (fun F ↦ (scalarEvaluation X R F).toAddCommGrpIso) (fun g ↦ by
    ext f
    exact scalarEvaluation_natural X R f g)

/-- The analogous identification for the original integer coefficient. -/
def ordinaryEvaluationIso : preadditiveCoyoneda.obj (op (ordinaryCoefficient X)) ≅
    ordinaryGlobalSections X :=
  NatIso.ofComponents (fun F ↦ (ordinaryEvaluation X F).toAddCommGrpIso) (fun g ↦ by
    ext f
    exact ordinaryEvaluation_natural X f g)

instance scalarGlobalSections_additive : (scalarGlobalSections X R).Additive :=
  Functor.additive_of_iso (scalarEvaluationIso X R)

instance ordinaryGlobalSections_additive : (ordinaryGlobalSections X).Additive :=
  Functor.additive_of_iso (ordinaryEvaluationIso X)

end HigherToposTheory.ResolutionGlobalSections

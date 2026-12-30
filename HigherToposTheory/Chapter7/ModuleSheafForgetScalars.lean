module

public import HigherToposTheory.Chapter7.OpenExtensionByZeroBoundary
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Forgetting scalar actions on sheaves

The actual forgetful functor to abelian sheaves is exact and preserves and
reflects flasqueness. The original coefficient map from the constant
integer sheaf to the underlying constant scalar sheaf identifies the two
degree-zero Hom groups by evaluation at their respective unit sections.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite TopCat TopologicalSpace

namespace HigherToposTheory.FlasqueCohomology

universe u

noncomputable section

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- Restriction to integers followed by the equivalence from integer modules
to abelian groups. This is literally the usual underlying additive group
on modules and their linear maps. -/
abbrev underlyingAdditive : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  ModuleCat.restrictScalars (Int.castRingHom R) ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat

theorem underlyingAdditive_eq_forget₂ :
    underlyingAdditive R = forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} := rfl

/-- The underlying abelian sheaf, given by postcomposition with actual
restriction of scalars and forgetting the integer module structure. -/
abbrev forgetScalars : X.Sheaf (ModuleCat.{u} R) ⥤ X.Sheaf AddCommGrpCat.{u} :=
  sheafCompose (Opens.grothendieckTopology X) (underlyingAdditive R)

/-- Since postcomposition already takes sheaves to sheaves, composing and
sheafifying gives the same functor, via the sheafification counit. -/
def forgetScalarsIso :
    CategoryTheory.Sheaf.composeAndSheafify (Opens.grothendieckTopology X)
      (underlyingAdditive R) ≅ forgetScalars X R :=
  (Functor.associator (sheafToPresheaf _ _)
    ((Functor.whiskeringRight _ _ _).obj (underlyingAdditive R))
    (presheafToSheaf _ _)).symm ≪≫
    isoWhiskerLeft (forgetScalars X R)
      (asIso (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).counit) ≪≫
    Functor.rightUnitor _

instance forgetScalars_isLeftAdjoint : (forgetScalars X R).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (forgetScalarsIso X R)

instance forgetScalars_isRightAdjoint : (forgetScalars X R).IsRightAdjoint := inferInstance

instance forgetScalars_preservesFiniteLimits : PreservesFiniteLimits (forgetScalars X R) :=
  inferInstance

instance forgetScalars_preservesFiniteColimits : PreservesFiniteColimits (forgetScalars X R) :=
  inferInstance

instance forgetScalars_additive : (forgetScalars X R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The same restriction maps are surjective before and after forgetting
the scalar action. -/
theorem forgetScalars_isFlasque_iff (F : X.Sheaf (ModuleCat.{u} R)) :
    ((forgetScalars X R).obj F).IsFlasque ↔ F.IsFlasque := by
  constructor
  · intro h
    let := h
    constructor
    intro U V i
    exact (ModuleCat.epi_iff_surjective _).2
      ((AddCommGrpCat.epi_iff_surjective _).1
        (TopCat.Presheaf.IsFlasque.epi (F := ((forgetScalars X R).obj F).obj) i))
  · intro h
    let := h
    constructor
    intro U V i
    exact (AddCommGrpCat.epi_iff_surjective _).2
      ((ModuleCat.epi_iff_surjective (F.obj.map i)).1
        (TopCat.Presheaf.IsFlasque.epi (F := F.obj) i))

/-- The original constant scalar coefficient. -/
abbrev moduleCoefficient : X.Sheaf (ModuleCat.{u} R) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The original constant integer coefficient used by Mathlib's sheaf cohomology. -/
abbrev abelianCoefficient : X.Sheaf AddCommGrpCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The homomorphism of underlying additive groups taking the integer
generator to the scalar unit. -/
def integerUnit :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (underlyingAdditive R).obj (ModuleCat.of R R) :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R)

/-- The canonical coefficient map, using the actual scalar-unit map and the
commutation of constant sheaf formation with scalar forgetting. -/
def coefficientMap : abelianCoefficient X ⟶ (forgetScalars X R).obj (moduleCoefficient X R) :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map (integerUnit R) ≫
    (constantCommuteCompose (Opens.grothendieckTopology X) (underlyingAdditive R)).inv.app _

/-- The actual Hom comparison: forget the scalar action, then precompose
with the original coefficient map. -/
abbrev homComparison (F : X.Sheaf (ModuleCat.{u} R)) (f : moduleCoefficient X R ⟶ F) :
    abelianCoefficient X ⟶ (forgetScalars X R).obj F :=
  coefficientMap X R ≫ (forgetScalars X R).map f

abbrev moduleAdj := constantSheafAdj (Opens.grothendieckTopology X)
  (ModuleCat.{u} R) (isTerminalTop (α := Opens X))

abbrev abelianAdj := constantSheafAdj (Opens.grothendieckTopology X)
  AddCommGrpCat.{u} (isTerminalTop (α := Opens X))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the scalar unit agrees literally with evaluation at the
integer unit after the comparison. -/
theorem homComparison_adjoint (F : X.Sheaf (ModuleCat.{u} R))
    (f : moduleCoefficient X R ⟶ F) :
    (abelianAdj X).homEquiv _ _ (homComparison X R F f) =
      integerUnit R ≫ (underlyingAdditive R).map ((moduleAdj X R).homEquiv _ _ f) := by
  apply (abelianAdj X).homEquiv _ _ |>.symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rw [homComparison, coefficientMap]
  conv_lhs =>
    arg 2
    arg 2
    rw [← (moduleAdj X R).homEquiv _ _ |>.symm_apply_apply f, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [← constantSheafAdj_counit_w (Opens.grothendieckTopology X) (underlyingAdditive R) F isTerminalTop]
  have hnat := (constantCommuteCompose (Opens.grothendieckTopology X)
    (underlyingAdditive R)).hom.naturality ((moduleAdj X R).homEquiv _ _ f)
  change (forgetScalars X R).map
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat R)).map
        ((moduleAdj X R).homEquiv _ _ f)) ≫
        (constantCommuteCompose (Opens.grothendieckTopology X) (underlyingAdditive R)).hom.app
          (F.obj.obj (op ⊤)) = _ at hnat
  rw [reassoc_of% hnat]
  simp

private theorem evalInteger (G : AddCommGrpCat.{u}) (f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G) :
    G.uliftZMultiplesAddEquiv f = f ⟨1⟩ := by
  rfl

/-- The original integer coefficient generator maps to the scalar unit. -/
@[simp] theorem integerUnit_one : (integerUnit R ⟨1⟩ : R) = (1 : R) := by
  have h := (AddCommGrpCat.uliftZMultiplesAddEquiv ((underlyingAdditive R).obj
    (ModuleCat.of R R))).apply_symm_apply (1 : R)
  rw [evalInteger] at h
  exact h

/-- The two actual Hom groups compare bijectively. -/
theorem homComparison_bijective (F : X.Sheaf (ModuleCat.{u} R)) :
    Function.Bijective (homComparison X R F) := by
  let M := F.obj.obj (op ⊤)
  let eR : (moduleCoefficient X R ⟶ F) ≃ M :=
    ((moduleAdj X R).homEquiv _ _).trans
      (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R R M).toEquiv)
  let eZ : (abelianCoefficient X ⟶ (forgetScalars X R).obj F) ≃ M :=
    ((abelianAdj X).homEquiv _ _).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
  have he : (eZ : _ → M) ∘ homComparison X R F = eR := by
    funext f
    change AddCommGrpCat.uliftZMultiplesAddEquiv _ ((abelianAdj X).homEquiv _ _
      (homComparison X R F f)) = ((moduleAdj X R).homEquiv _ _ f) 1
    rw [homComparison_adjoint X R F f]
    rw [evalInteger]
    have hUnit : integerUnit R ⟨1⟩ = (1 : R) := by
      have h := ((AddCommGrpCat.uliftZMultiplesAddEquiv ((underlyingAdditive R).obj
        (ModuleCat.of R R))).apply_symm_apply (1 : R))
      rw [evalInteger] at h
      exact h
    change ((moduleAdj X R).homEquiv _ _ f) (integerUnit R ⟨1⟩) = _
    rw [hUnit]
  exact (eZ.comp_bijective _).1 (he.symm ▸ eR.bijective)

end

end HigherToposTheory.FlasqueCohomology

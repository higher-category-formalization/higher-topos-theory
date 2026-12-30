module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Sheaves.Abelian

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.CategoryTheory.Sites.Abelian

/-!
# The augmentation of the sheafified singular cochains

The integral cochain presheaf uses the ordinary, unnormalized singular
chains. The constant presheaf maps to degree zero by giving the same value
to every singular vertex. Sheafification gives the augmentation from the
ordinary constant sheaf.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SingularCochainSheaf

/-- Integer coefficients in the universe of the underlying space. -/
abbrev integers : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- The integral dual of nonnegatively graded chains. -/
@[expose] def integralDual :
    (ChainComplex AddCommGrpCat.{u} ℕ)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  opFunctor _ (ComplexShape.down ℕ) ⋙
    (preadditiveYoneda.obj integers.{u}).mapHomologicalComplex (ComplexShape.down ℕ).symm

/-- Singular integral cochains and pullback by precomposition. -/
@[expose] def cochainFunctor : TopCat.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  (((singularChainComplexFunctor AddCommGrpCat.{u}).obj integers.{u})).op ⋙ integralDual

private def chainAugment (S : SSet.{u}) : (S.chainComplex integers.{u}).X 0 ⟶ integers.{u} :=
  Sigma.desc (fun _ : S _⦋0⦌ ↦ 𝟙 integers.{u})

@[simp, reassoc]
private theorem vertex_chainAugment (S : SSet.{u}) (a : S _⦋0⦌) :
    S.ιChainComplex a ≫ chainAugment S = 𝟙 integers.{u} := by
  simp [chainAugment, SSet.ιChainComplex]

private theorem chainAugment_natural {S T : SSet.{u}} (f : S ⟶ T) :
    (SSet.chainComplexMap f integers.{u}).f 0 ≫ chainAugment T = chainAugment S := by
  apply SSet.chainComplex_hom_ext
  intro a
  simp

private theorem d_chainAugment (S : SSet.{u}) :
    (S.chainComplex integers.{u}).d 1 0 ≫ chainAugment S = 0 := by
  apply SSet.chainComplex_hom_ext
  intro a
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two]

private def scalarHomIso :
    integers.{u} ≅ (preadditiveYoneda.obj integers.{u}).obj (op integers.{u}) :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv integers.{u}).symm.toAddCommGrpIso

/-- A scalar gives the constant zero-cochain. -/
def augmentZero (X : TopCat.{u}) : integers.{u} ⟶ ((cochainFunctor.obj (op X))).X 0 :=
  scalarHomIso.hom ≫ (preadditiveYoneda.obj integers.{u}).map (chainAugment (TopCat.toSSet.obj X)).op

theorem augmentZero_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    augmentZero Y ≫ (cochainFunctor.map f.op).f 0 = augmentZero X := by
  change (_ ≫ (preadditiveYoneda.obj integers.{u}).map (chainAugment _).op) ≫
    (preadditiveYoneda.obj integers.{u}).map
      ((SSet.chainComplexMap (TopCat.toSSet.map f) integers.{u}).f 0).op = _
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, chainAugment_natural]
  rfl

/-- The constant zero-cochain is a cocycle, by the opposite signs of the two
endpoints of each singular edge. -/
theorem augmentZero_cocycle (X : TopCat.{u}) :
    augmentZero X ≫ (cochainFunctor.obj (op X)).d 0 1 = 0 := by
  change (_ ≫ (preadditiveYoneda.obj integers.{u}).map (chainAugment (TopCat.toSSet.obj X)).op) ≫
    (preadditiveYoneda.obj integers.{u}).map
      (((TopCat.toSSet.obj X).chainComplex integers.{u}).d 1 0).op = _
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, d_chainAugment, op_zero, Functor.map_zero,
    comp_zero]
  rfl

/-- A complex of presheaves. Its degreewise restriction maps are singular
cochain pullbacks along inclusions of opens. -/
@[expose] def presheafComplex (X : TopCat.{u}) : CochainComplex (X.Presheaf AddCommGrpCat.{u}) ℕ where
  X n := (Opens.toTopCat X).op ⋙ cochainFunctor ⋙ eval _ _ n
  d i j :=
    { app := fun U ↦ (cochainFunctor.obj ((Opens.toTopCat X).op.obj U)).d i j
      naturality := fun _ _ f ↦ (cochainFunctor.map ((Opens.toTopCat X).op.map f)).comm i j }
  shape i j h := NatTrans.ext (funext fun U ↦
    (cochainFunctor.obj ((Opens.toTopCat X).op.obj U)).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦
    (cochainFunctor.obj ((Opens.toTopCat X).op.obj U)).d_comp_d i j k)

abbrev constantIntegerPresheaf (X : TopCat.{u}) : X.Presheaf AddCommGrpCat.{u} :=
  (Functor.const (Opens X)ᵒᵖ).obj integers.{u}

/-- The augmentation in degree zero before sheafification. -/
def presheafAugmentZero (X : TopCat.{u}) : constantIntegerPresheaf X ⟶ (presheafComplex X).X 0 where
  app U := augmentZero ((Opens.toTopCat X).obj U.unop)
  naturality U V f := by
    change 𝟙 _ ≫ augmentZero _ = augmentZero _ ≫
      (cochainFunctor.map ((Opens.toTopCat X).map f.unop).op).f 0
    rw [Category.id_comp, augmentZero_naturality]

theorem presheafAugmentZero_cocycle (X : TopCat.{u}) :
    presheafAugmentZero X ≫ (presheafComplex X).d 0 1 = 0 :=
  NatTrans.ext (funext fun U ↦ augmentZero_cocycle ((Opens.toTopCat X).obj U.unop))

private abbrev integerSheafification (X : TopCat.{u}) :=
  presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The complex of sheaves obtained by degreewise sheafification. -/
@[expose] def sheafComplex (X : TopCat.{u}) : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (presheafComplex X)

/-- The ordinary constant integer sheaf maps to singular zero-cochains. -/
def sheafAugmentZero (X : TopCat.{u}) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u} ⟶
      (sheafComplex X).X 0 :=
  (integerSheafification X).map (presheafAugmentZero X)

theorem sheafAugmentZero_cocycle (X : TopCat.{u}) :
    sheafAugmentZero X ≫ (sheafComplex X).d 0 1 = 0 := by
  change (integerSheafification X).map (presheafAugmentZero X) ≫
    (integerSheafification X).map ((presheafComplex X).d 0 1) = 0
  rw [← Functor.map_comp, presheafAugmentZero_cocycle, Functor.map_zero]

/-- Evaluation of the augmentation at any singular vertex returns the input scalar. -/
theorem augmentZero_vertex (X : TopCat.{u}) (a : (TopCat.toSSet.obj X) _⦋0⦌)
    (z : integers.{u}) :
    (((TopCat.toSSet.obj X).ιChainComplex a ≫ (augmentZero X z)) (ULift.up 1)) = z := by
  change (((TopCat.toSSet.obj X).ιChainComplex a ≫
    chainAugment (TopCat.toSSet.obj X) ≫ AddCommGrpCat.ofHom (uliftZMultiplesHom _ z))
    (ULift.up 1)) = z
  rw [vertex_chainAugment_assoc]
  change (1 : ℤ) • z = z
  exact one_zsmul _

/-- The augmentation before sheafification, as a map of cochain complexes. -/
def presheafAugmentation (X : TopCat.{u}) :
    (CochainComplex.single₀ _).obj (constantIntegerPresheaf X) ⟶ presheafComplex X :=
  mkHomFromSingle (presheafAugmentZero X) (fun j h ↦ by
    have : j = 1 := h.symm
    subst j
    exact presheafAugmentZero_cocycle X)

/-- The augmentation from the ordinary constant sheaf in degree zero to the
sheafified singular cochain complex. -/
def sheafAugmentation (X : TopCat.{u}) :
    (CochainComplex.single₀ _).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u}) ⟶
      sheafComplex X :=
  mkHomFromSingle (sheafAugmentZero X) (fun j h ↦ by
    have : j = 1 := h.symm
    subst j
    exact sheafAugmentZero_cocycle X)

end HigherToposTheory.SingularCochainSheaf

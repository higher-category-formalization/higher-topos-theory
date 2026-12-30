module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.BoundedConeEvaluation
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.ShortExactSecondCone
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.RawDerivedBoundary

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.DerivedBoundaryCochains
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalOrdinary

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite Pretriangulated
open HigherToposTheory DerivedProperBaseChange OpenExtensionByZero FlasqueCohomology

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{0}}

local instance ordinaryConeGroupDerived : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance ordinaryConeSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "Inc" => DerivedCategory.Plus.ι
local notation "emb" => ComplexShape.embeddingUpNat

abbrev AbSh := X.Sheaf AddCommGrpCat.{0}

def oneTermPlus (F : AbSh (X := X)) : CochainComplex.Plus (AbSh (X := X)) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj F, ⟨0, inferInstance⟩⟩

def oneTermBoundary (V : Opens X) :
    oneTermPlus (ordinaryIntegerCoefficient X) ⟶
      oneTermPlus ((boundaryDirectImage V).obj (ordinaryIntegerCoefficient (boundarySpace V))) :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map (ordinaryBoundaryRestriction V))

private def oneTermExtensionIso (F : AbSh (X := X)) :
    extendPlus.obj ((CochainComplex.single₀ _).obj F) ≅ oneTermPlus F :=
  ObjectProperty.isoMk _ (extendSingleIso emb F 0 0 rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem oneTermExtensionIso_natural {F G : AbSh (X := X)} (f : F ⟶ G) :
    extendPlus.map ((CochainComplex.single₀ _).map f) ≫ (oneTermExtensionIso G).hom =
      (oneTermExtensionIso F).hom ≫
        (ObjectProperty.homMk (X := oneTermPlus F) (Y := oneTermPlus G)
          ((CochainComplex.singleFunctor _ 0).map f)) := by
  apply ObjectProperty.hom_ext
  change extendMap ((CochainComplex.single₀ _).map f) emb ≫ (extendSingleIso emb G 0 0 rfl).hom =
    (extendSingleIso emb F 0 0 rfl).hom ≫ (CochainComplex.singleFunctor _ 0).map f
  apply to_single_hom_ext
  simp only [comp_f, extendSingleIso_hom_f]
  rw [extendMap_f ((CochainComplex.single₀ _).map f) emb (i := 0) (i' := 0) rfl]
  simp [CochainComplex.singleFunctor, CochainComplex.single₀, single_map_f_self]

private def oneTermAmbientAug (X : TopCat.{0}) :
    oneTermPlus (ordinaryIntegerCoefficient X) ⟶ singularCochainComplexPlus X :=
  (oneTermExtensionIso _).inv ≫ extendPlus.map (bookAugmentation X)

private def oneTermBoundaryAug (V : Opens X) :
    oneTermPlus ((boundaryDirectImage V).obj (ordinaryIntegerCoefficient (boundarySpace V))) ⟶
      pushedBoundaryCochainsPlus V :=
  (oneTermExtensionIso _).inv ≫ extendPlus.map (bookBoundaryAugmentation V)

set_option backward.isDefEq.respectTransparency false in
private theorem oneTermAug_square (V : Opens X) :
    oneTermAmbientAug X ≫ boundaryCochainsRestrictionPlus V =
      oneTermBoundary V ≫ oneTermBoundaryAug V := by
  let e := oneTermExtensionIso (ordinaryIntegerCoefficient X)
  let e' := oneTermExtensionIso ((boundaryDirectImage V).obj (ordinaryIntegerCoefficient (boundarySpace V)))
  let r := extendPlus.map ((CochainComplex.single₀ _).map (ordinaryBoundaryRestriction V))
  have h : r ≫ e'.hom = e.hom ≫ oneTermBoundary V := oneTermExtensionIso_natural _
  have hr : oneTermBoundary V ≫ e'.inv = e.inv ≫ r := by
    apply (cancel_mono e'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  change (e.inv ≫ extendPlus.map (bookAugmentation X)) ≫ _ =
    oneTermBoundary V ≫ (e'.inv ≫ extendPlus.map (bookBoundaryAugmentation V))
  have hs : extendPlus.map (bookAugmentation X) ≫ boundaryCochainsRestrictionPlus V =
      r ≫ extendPlus.map (bookBoundaryAugmentation V) := extendedBookAugmentation_square V
  rw [Category.assoc, hs, ← Category.assoc (oneTermBoundary V), hr, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private def ordinaryBoundaryTriangleForget (V : Opens X) :
    (Inc).mapTriangle.obj (ordinaryBoundaryTriangle V) ≅
      (ordinaryBoundarySequence_shortExact V).singleTriangle :=
  let S := ordinaryBoundarySequence V
  let e := DerivedCategory.Plus.singleFunctorιIso (X.Sheaf AddCommGrpCat.{0}) 0
  Triangle.isoMk _ _ (e.app _) (e.app _) (e.app _)
    (e.hom.naturality S.f) (e.hom.naturality S.g) (by
      simp only [Functor.mapTriangle_obj, ordinaryBoundaryTriangle, Triangle.mk_mor₃, Category.assoc]
      let a := (DerivedCategory.Plus.singleFunctor _ 0).obj S.X₁
      let δ := (ordinaryBoundarySequence_shortExact V).singleδ
      change (Inc).map ((Inc).preimage (e.hom.app S.X₃ ≫ δ ≫ (e.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
        ((Inc).commShiftIso (1 : ℤ)).inv.app a)) ≫ ((Inc).commShiftIso (1 : ℤ)).hom.app a ≫
          (e.hom.app S.X₁)⟦(1 : ℤ)⟧' = e.hom.app S.X₃ ≫ δ
      simp only [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app_assoc]
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id])

/-- The rotated Book coefficient triangle is the cone of the coefficient
boundary map in the bounded-below derived category. -/
def ordinaryBoundarySecondCone (V : Opens X) :
    (ordinaryBoundaryTriangle V).rotate ≅
      (Q₊).mapTriangle.obj (boundedConeTriangle (oneTermBoundary V)) :=
  (Inc).mapTriangle.preimageIso ((Functor.mapTriangleRotateIso (Inc)).symm.app _ ≪≫
    (rotate _).mapIso (ordinaryBoundaryTriangleForget V ≪≫
      (ordinaryBoundarySequence_shortExact V).singleTriangleIso) ≪≫
    rotateShortExactConeIso ((ordinaryBoundarySequence_shortExact V).map_of_exact
      (HomologicalComplex.single _ (.up ℤ) 0)) ≪≫ (boundedDerivedConeForget (oneTermBoundary V)).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem oneTermAmbientAug_quasiIso (hX : QuasiIso (sheafAugmentation X)) :
    QuasiIso (oneTermAmbientAug X).hom := by
  change QuasiIso ((extendSingleIso emb (ordinaryIntegerCoefficient X) 0 0 rfl).inv ≫
    extendMap (bookAugmentation X) emb)
  exact quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' :=
    (quasiIso_extendMap_iff _ _).2 (bookAugmentation_quasiIso X hX))

set_option backward.isDefEq.respectTransparency false in
private theorem oneTermBoundaryAug_quasiIso (V : Opens X)
    (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    QuasiIso (oneTermBoundaryAug V).hom := by
  change QuasiIso ((extendSingleIso emb ((boundaryDirectImage V).obj
    (ordinaryIntegerCoefficient (boundarySpace V))) 0 0 rfl).inv ≫ extendMap (bookBoundaryAugmentation V) emb)
  exact quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' :=
    (quasiIso_extendMap_iff _ _).2 (bookBoundaryAugmentation_quasiIso V hA))

/-- The rotated triangle of the ordinary coefficient identifies with the
cone of the actual sheafified singular restriction, before taking sections. -/
def ordinaryBoundaryFlasqueCone (V : Opens X) (hX : QuasiIso (sheafAugmentation X))
    (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    (ordinaryBoundaryTriangle V).rotate ≅
      (Q₊).mapTriangle.obj (boundedConeTriangle (boundaryCochainsRestrictionPlus V)) :=
  ordinaryBoundarySecondCone V ≪≫ boundedDerivedConeMapIso
    (oneTermAmbientAug X) (oneTermBoundaryAug V) (oneTermAug_square V).symm
    (oneTermAmbientAug_quasiIso hX) (oneTermBoundaryAug_quasiIso V hA)

end HigherToposTheory.SingularCochainSheaf

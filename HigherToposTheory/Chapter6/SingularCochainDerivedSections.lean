module

public import HigherToposTheory.Chapter6.SingularCochainSheafFlasque
public import HigherToposTheory.Chapter7.FlasqueDerivedSections

/-!
# Derived sections of the singular cochain resolution

The actual sheafified singular cochain complex computes the derived sections
of the ordinary constant integer sheaf whenever its augmentation is a
quasi-isomorphism. The comparison commutes with restriction between opens.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape TopologicalSpace Opposite
open HigherToposTheory.FlasqueCohomology

universe u

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{u}}

local notation "Γₒ" U => Functor.obj (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat) (op U)

local instance (U : Opens X) : Functor.Additive
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) :=
  inferInstanceAs (Functor.Additive (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))

/-- The actual singular cochain sheaves in integer degrees, extended by zero
in negative degrees. -/
@[expose] def singularCochainComplexPlus (X : TopCat.{u}) : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u}) :=
  ⟨(sheafComplex X).extend embeddingUpNat, 0, inferInstance⟩

/-- The ordinary constant sheaf with the integral coefficients of the singular complex. -/
abbrev constantIntegerSheaf (X : TopCat.{u}) : X.Sheaf AddCommGrpCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u}

private def coefficientPlus (X : TopCat.{u}) : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u}) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj (constantIntegerSheaf X), 0, inferInstance⟩

private def augmentationPlus (X : TopCat.{u}) :
    coefficientPlus X ⟶ singularCochainComplexPlus X :=
  ObjectProperty.homMk ((extendSingleIso embeddingUpNat (constantIntegerSheaf X) 0 0 rfl).inv ≫
    (embeddingUpNat.extendFunctor _).map (sheafAugmentation X))

private theorem augmentationPlus_quasiIso (h : QuasiIso (sheafAugmentation X)) :
    QuasiIso (augmentationPlus X).hom := by
  let e := extendSingleIso embeddingUpNat (constantIntegerSheaf X) 0 0 rfl
  let f := (embeddingUpNat.extendFunctor _).map (sheafAugmentation X)
  have hf : QuasiIso f := (quasiIso_extendMap_iff _ _).2 h
  have he : QuasiIso e.inv := inferInstance
  change QuasiIso (e.inv ≫ f)
  exact quasiIso_comp e.inv f (hφ := he) (hφ' := hf)

private theorem singularCochainComplexPlus_isFlasque [PseudoMetrizableSpace X] (i : ℤ) :
    TopCat.Sheaf.IsFlasque ((singularCochainComplexPlus X).obj.X i) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact abelianFlasque_of_iso
      (extendXIso (sheafComplex X) embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)
  · have hzero : IsZero ((singularCochainComplexPlus X).obj.X i) :=
      CochainComplex.isZero_of_isStrictlyGE ((sheafComplex X).extend embeddingUpNat) 0 i (by omega)
    constructor
    intro _U V j
    exact (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj V).map_isZero
      hzero).epi _

variable [HasDerivedCategory (X.Sheaf AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}]
variable [PseudoMetrizableSpace X]

private def coefficientDerivedIso (X : TopCat.{u}) [HasDerivedCategory (X.Sheaf AddCommGrpCat.{u})] :
    DerivedCategory.Plus.Q.obj (coefficientPlus X) ≅
      (DerivedCategory.Plus.singleFunctor (X.Sheaf AddCommGrpCat.{u}) 0).obj (constantIntegerSheaf X) :=
  DerivedCategory.Plus.ι.preimageIso (Iso.refl _)

/-- Derived sections of the constant integer sheaf, computed on the chosen open
by sections of the actual singular cochain sheaves. -/
def singularDerivedSectionsIso (U : Opens X) (h : QuasiIso (sheafAugmentation X)) :
    DerivedCategory.Plus.Q.obj ((Γₒ U).mapCochainComplexPlus.obj (singularCochainComplexPlus X)) ≅
      (Γₒ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantIntegerSheaf X)) :=
  flasqueResolutionSectionsIso U (augmentationPlus X) (augmentationPlus_quasiIso h)
    singularCochainComplexPlus_isFlasque ≪≫
      (Γₒ U).rightDerivedFunctorPlus.mapIso (coefficientDerivedIso X)

/-- The singular cochain computation commutes with the actual derived
restriction of sections. -/
theorem singularDerivedSectionsIso_natural_open {U V : Opens X} (i : V ⟶ U)
    (h : QuasiIso (sheafAugmentation X)) :
    let τ := (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map i.op
    DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (singularCochainComplexPlus X)) ≫
        (singularDerivedSectionsIso V h).hom =
      (singularDerivedSectionsIso U h).hom ≫ τ.rightDerivedFunctorPlus.app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantIntegerSheaf X)) := by
  intro τ
  simp only [singularDerivedSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  have hn := flasqueResolutionSectionsIso_natural_open i (augmentationPlus X)
    (augmentationPlus_quasiIso h) singularCochainComplexPlus_isFlasque
  rw [← Category.assoc, hn, Category.assoc]
  congr 1
  exact (τ.rightDerivedFunctorPlus.naturality (coefficientDerivedIso X).hom).symm

end HigherToposTheory.SingularCochainSheaf

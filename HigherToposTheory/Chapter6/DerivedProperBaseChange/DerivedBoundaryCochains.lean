module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.AugmentationBoundaryMap
public import HigherToposTheory.Chapter7.FlasqueResolutionMap
public import HigherToposTheory.Chapter6.SingularCochainResolution
public import HigherToposTheory.Chapter6.SingularCochainDerivedSections

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.AugmentationBoundaryMap
import all HigherToposTheory.Chapter6.SingularCochainDerivedSections

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open HigherToposTheory DerivedProperBaseChange OpenExtensionByZero FlasqueCohomology ResolutionGlobalSections

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{0}}

private abbrev AbSheaf (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}
private abbrev eNat := ComplexShape.embeddingUpNat

local instance (V : Opens X) : (boundaryDirectImage V).Additive := by
  let : (boundaryDirectImage V).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (boundaryInclusion V)).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _
local instance (V : Opens X) : (boundaryDirectImage V).PreservesHomology :=
  boundaryDirectImage_preservesHomology V
local instance : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _
local instance (U : Opens X) : (abelianOpenSections U).Additive :=
  inferInstanceAs (Functor.Additive (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))

private abbrev pushNat (V : Opens X) :=
  (boundaryDirectImage V).mapHomologicalComplex (.up ℕ)

private def bookAugmentation (X : TopCat.{0}) :
    (CochainComplex.single₀ _).obj (ordinaryIntegerCoefficient X) ⟶ sheafComplex X :=
  (CochainComplex.single₀ _).map (ordinaryIntegerCoefficientIso X).hom ≫ sheafAugmentation X

private theorem bookAugmentation_quasiIso (X : TopCat.{0})
    (h : QuasiIso (sheafAugmentation X)) : QuasiIso (bookAugmentation X) :=
  quasiIso_comp _ _ (hφ := (quasiIso_of_isIso _)) (hφ' := h)

private def bookBoundaryAugmentation (V : Opens X) :
    (CochainComplex.single₀ _).obj
      ((boundaryDirectImage V).obj (ordinaryIntegerCoefficient (boundarySpace V))) ⟶
      (pushNat V).obj (sheafComplex (boundarySpace V)) :=
  (singleMapHomologicalComplex (boundaryDirectImage V) (.up ℕ) 0).inv.app _ ≫
    (pushNat V).map (bookAugmentation (boundarySpace V))

private theorem bookBoundaryAugmentation_quasiIso (V : Opens X)
    (h : QuasiIso (sheafAugmentation (boundarySpace V))) :
    QuasiIso (bookBoundaryAugmentation V) := by
  have := bookAugmentation_quasiIso (boundarySpace V) h
  exact quasiIso_comp (hφ := quasiIso_of_isIso _) (hφ' := quasiIso_map_of_preservesHomology _ _) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem bookAugmentation_square (V : Opens X) :
    bookAugmentation X ≫ sheafCochainDirectImageMap (boundaryInclusion V) =
      (CochainComplex.single₀ _).map (ordinaryBoundaryRestriction V) ≫ bookBoundaryAugmentation V := by
  let F := CochainComplex.single₀ (AbSheaf X)
  let A := boundarySpace V
  let P := boundaryDirectImage V
  let e := (singleMapHomologicalComplex P (.up ℕ) 0).inv
  have hn := e.naturality (ordinaryIntegerCoefficientIso A).hom
  change F.map (P.map (ordinaryIntegerCoefficientIso A).hom) ≫ e.app (ordinaryCoefficient A) =
    e.app (ordinaryIntegerCoefficient A) ≫ (pushNat V).map
      ((CochainComplex.single₀ (AbSheaf A)).map (ordinaryIntegerCoefficientIso A).hom) at hn
  rw [bookAugmentation, Category.assoc, sheafCochainAugmentationDirectImage]
  simp only [bookBoundaryAugmentation, bookAugmentation, Functor.map_comp]
  rw [← Category.assoc (e.app _) ((pushNat V).map _) ((pushNat V).map _), ← hn]
  simp only [constantCochainDirectImageMap, Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ordinaryBoundaryRestriction_coefficientIso]

private def extendPlus {C : Type*} [Category C] [HasZeroObject C] [HasZeroMorphisms C]
    [Preadditive C] : CochainComplex C ℕ ⥤ CochainComplex.Plus C where
  obj K := ⟨K.extend eNat, ⟨0, inferInstance⟩⟩
  map f := ObjectProperty.homMk ((eNat.extendFunctor C).map f)
  map_id K := by
    apply ObjectProperty.hom_ext
    exact (eNat.extendFunctor C).map_id K
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (eNat.extendFunctor C).map_comp f g

private theorem extendPlus_quasiIso {C : Type*} [Category C] [Abelian C]
    {K L : CochainComplex C ℕ} {f : K ⟶ L} (h : QuasiIso f) :
    QuasiIso ((extendPlus.map f).hom) :=
by
  change QuasiIso (extendMap f eNat)
  exact (quasiIso_extendMap_iff _ _).2 h

private theorem extendedBookAugmentation_square (V : Opens X) :
    extendPlus.map (bookAugmentation X) ≫
      extendPlus.map (sheafCochainDirectImageMap (boundaryInclusion V)) =
    extendPlus.map ((CochainComplex.single₀ _).map (ordinaryBoundaryRestriction V)) ≫
      extendPlus.map (bookBoundaryAugmentation V) := by
  rw [← Functor.map_comp, ← Functor.map_comp, bookAugmentation_square]

private theorem pushedDegree_isFlasque (V : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] (n : ℕ) :
    TopCat.Sheaf.IsFlasque (((pushNat V).obj (sheafComplex (boundarySpace V))).X n) := by
  let h : TopCat.Sheaf.IsFlasque ((sheafComplex (boundarySpace V)).X n) := inferInstance
  constructor
  intro U U' i
  exact h.epi (((Opens.map (boundaryInclusion V)).op).map i)

private theorem boundaryPlus_isFlasque (V : Opens X) [PseudoMetrizableSpace (boundarySpace V)] (j : ℤ) :
    TopCat.Sheaf.IsFlasque ((extendPlus.obj ((pushNat V).obj (sheafComplex (boundarySpace V)))).obj.X j) := by
  let L := (pushNat V).obj (sheafComplex (boundarySpace V))
  by_cases hj : 0 ≤ j
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    let h : TopCat.Sheaf.IsFlasque (L.X n) := pushedDegree_isFlasque V n
    exact abelianFlasque_of_iso (extendXIso L eNat (i := n) (i' := (n : ℤ)) rfl)
  · have hzero : IsZero ((L.extend eNat).X j) :=
      CochainComplex.isZero_of_isStrictlyGE (L.extend eNat) 0 j (by omega)
    constructor
    intro _U U' i
    exact ((abelianOpenSections U'.unop).map_isZero hzero).epi _

private def extendedCoefficientDerivedIso (F : X.Sheaf AddCommGrpCat.{0}) :
    DerivedCategory.Plus.Q.obj (extendPlus.obj ((CochainComplex.single₀ _).obj F)) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj F :=
  DerivedCategory.Plus.ι.preimageIso
    (DerivedCategory.Q.mapIso (extendSingleIso eNat F 0 0 rfl))

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientDerivedIso_natural {F G : X.Sheaf AddCommGrpCat.{0}} (f : F ⟶ G) :
    DerivedCategory.Plus.Q.map (extendPlus.map ((CochainComplex.single₀ _).map f)) ≫
        (extendedCoefficientDerivedIso G).hom =
      (extendedCoefficientDerivedIso F).hom ≫ (DerivedCategory.Plus.singleFunctor _ 0).map f := by
  apply DerivedCategory.Plus.ι.map_injective
  simp only [extendedCoefficientDerivedIso, Functor.map_comp,
    Functor.preimageIso_hom, Functor.map_preimage, Functor.mapIso_hom]
  change DerivedCategory.Q.map (extendMap ((CochainComplex.single₀ _).map f) eNat) ≫
      DerivedCategory.Q.map (extendSingleIso eNat G 0 0 rfl).hom =
    DerivedCategory.Q.map (extendSingleIso eNat F 0 0 rfl).hom ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map f)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply to_single_hom_ext
  simp only [comp_f, extendSingleIso_hom_f]
  rw [extendMap_f ((CochainComplex.single₀ _).map f) eNat (i := 0) (i' := 0) rfl]
  simp [CochainComplex.singleFunctor, CochainComplex.single₀, single_map_f_self]

/-- The complex of boundary cochain sheaves pushed into the ambient space,
extended by zero to negative degrees. -/
def pushedBoundaryCochainsPlus (V : Opens X) :
    CochainComplex.Plus (X.Sheaf AddCommGrpCat.{0}) :=
  extendPlus.obj ((pushNat V).obj (sheafComplex (boundarySpace V)))

/-- The actual restriction between the complexes of singular cochain sheaves. -/
def boundaryCochainsRestrictionPlus (V : Opens X) :
    singularCochainComplexPlus X ⟶ pushedBoundaryCochainsPlus V :=
  extendPlus.map (sheafCochainDirectImageMap (boundaryInclusion V))

/-- The ambient vertex of the ordinary triangle is computed by the actual
singular cochain sheaf on that open. -/
def bookAmbientDerivedSectionsIso [PseudoMetrizableSpace X] (V U : Opens X) (h : QuasiIso (sheafAugmentation X)) :
    DerivedCategory.Plus.Q.obj ((abelianOpenSections U).mapCochainComplexPlus.obj
      (singularCochainComplexPlus X)) ≅ (derivedBoundarySectionTriangle V U).obj₂ :=
  flasqueResolutionSectionsIso U (extendPlus.map (bookAugmentation X))
    (extendPlus_quasiIso (bookAugmentation_quasiIso X h)) singularCochainComplexPlus_isFlasque ≪≫
    (abelianOpenSections U).rightDerivedFunctorPlus.mapIso (extendedCoefficientDerivedIso _)

/-- The boundary vertex of the ordinary triangle is computed by the section
complex of the pushed singular cochain sheaf. -/
def bookBoundaryDerivedSectionsIso (V U : Opens X) [PseudoMetrizableSpace (boundarySpace V)]
    (h : QuasiIso (sheafAugmentation (boundarySpace V))) :
    DerivedCategory.Plus.Q.obj ((abelianOpenSections U).mapCochainComplexPlus.obj
      (pushedBoundaryCochainsPlus V)) ≅ (derivedBoundarySectionTriangle V U).obj₃ :=
  flasqueResolutionSectionsIso U (extendPlus.map (bookBoundaryAugmentation V))
    (extendPlus_quasiIso (bookBoundaryAugmentation_quasiIso V h)) (boundaryPlus_isFlasque V) ≪≫
    (abelianOpenSections U).rightDerivedFunctorPlus.mapIso (extendedCoefficientDerivedIso _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual second leg of the ordinary derived triangle is represented by
restriction of the singular cochain sheaves on every ambient open. -/
theorem bookDerivedSections_restriction [PseudoMetrizableSpace X] (V U : Opens X) [PseudoMetrizableSpace (boundarySpace V)]
    (hX : QuasiIso (sheafAugmentation X))
    (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    DerivedCategory.Plus.Q.map ((abelianOpenSections U).mapCochainComplexPlus.map
      (boundaryCochainsRestrictionPlus V)) ≫ (bookBoundaryDerivedSectionsIso V U hA).hom =
      (bookAmbientDerivedSectionsIso V U hX).hom ≫ (derivedBoundarySectionTriangle V U).mor₂ := by
  let R := (abelianOpenSections U).rightDerivedFunctorPlus
  let r := ordinaryBoundaryRestriction V
  have h := flasqueResolutionSectionsIso_natural_map U
    (extendPlus.map ((CochainComplex.single₀ _).map r)) (boundaryCochainsRestrictionPlus V)
    (extendedBookAugmentation_square V) (extendPlus_quasiIso (bookAugmentation_quasiIso X hX))
    (extendPlus_quasiIso (bookBoundaryAugmentation_quasiIso V hA))
    singularCochainComplexPlus_isFlasque (boundaryPlus_isFlasque V)
  simp only [bookBoundaryDerivedSectionsIso, bookAmbientDerivedSectionsIso, Iso.trans_hom,
    Functor.mapIso_hom, ← Category.assoc]
  rw [h, Category.assoc]
  change _ ≫ R.map (DerivedCategory.Plus.Q.map (extendPlus.map ((CochainComplex.single₀ _).map r))) ≫
      R.map (extendedCoefficientDerivedIso _).hom =
    (_ ≫ R.map (extendedCoefficientDerivedIso _).hom) ≫
      R.map ((DerivedCategory.Plus.singleFunctor _ 0).map r)
  rw [Category.assoc, ← R.map_comp, ← R.map_comp, coefficientDerivedIso_natural]

/-- Restriction of cochain sections along an inclusion between ambient opens. -/
def restrictComplexPlus {U U' : Opens X} (h : U' ≤ U) :
    (abelianOpenSections U).mapCochainComplexPlus ⟶
      (abelianOpenSections U').mapCochainComplexPlus :=
  ((CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
    (homOfLE h).op).mapCochainComplexPlus

/-- Restriction of ordinary derived sections along an inclusion between opens. -/
def restrictDerivedPlus {U U' : Opens X} (h : U' ≤ U) :
    (abelianOpenSections U).rightDerivedFunctorPlus ⟶
      (abelianOpenSections U').rightDerivedFunctorPlus :=
  ((CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
    (homOfLE h).op).rightDerivedFunctorPlus

set_option backward.isDefEq.respectTransparency false in
/-- The ambient comparison commutes with restriction between opens. -/
theorem bookAmbientDerivedSectionsIso_natural [PseudoMetrizableSpace X]
    (V : Opens X) {U U' : Opens X} (i : U' ≤ U) (h : QuasiIso (sheafAugmentation X)) :
    DerivedCategory.Plus.Q.map ((restrictComplexPlus i).app (singularCochainComplexPlus X)) ≫
      (bookAmbientDerivedSectionsIso V U' h).hom =
    (bookAmbientDerivedSectionsIso V U h).hom ≫
      (restrictDerivedPlus i).app (ordinaryBoundaryTriangle V).obj₂ := by
  let e := extendedCoefficientDerivedIso (ordinaryIntegerCoefficient X)
  let τ := restrictDerivedPlus i
  have h₁ := flasqueResolutionSectionsIso_natural_open (homOfLE i)
    (extendPlus.map (bookAugmentation X)) (extendPlus_quasiIso (bookAugmentation_quasiIso X h))
    singularCochainComplexPlus_isFlasque
  simp only [bookAmbientDerivedSectionsIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  erw [h₁]
  simp only [Category.assoc]
  congr 1
  exact (τ.naturality e.hom).symm

set_option backward.isDefEq.respectTransparency false in
/-- The boundary comparison commutes with restriction between ambient opens. -/
theorem bookBoundaryDerivedSectionsIso_natural (V : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] {U U' : Opens X} (i : U' ≤ U)
    (h : QuasiIso (sheafAugmentation (boundarySpace V))) :
    DerivedCategory.Plus.Q.map ((restrictComplexPlus i).app (pushedBoundaryCochainsPlus V)) ≫
      (bookBoundaryDerivedSectionsIso V U' h).hom =
    (bookBoundaryDerivedSectionsIso V U h).hom ≫
      (restrictDerivedPlus i).app (ordinaryBoundaryTriangle V).obj₃ := by
  let e := extendedCoefficientDerivedIso
    ((boundaryDirectImage V).obj (ordinaryIntegerCoefficient (boundarySpace V)))
  let τ := restrictDerivedPlus i
  have h₁ := flasqueResolutionSectionsIso_natural_open (homOfLE i)
    (extendPlus.map (bookBoundaryAugmentation V))
    (extendPlus_quasiIso (bookBoundaryAugmentation_quasiIso V h)) (boundaryPlus_isFlasque V)
  simp only [bookBoundaryDerivedSectionsIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  erw [h₁]
  simp only [Category.assoc]
  congr 1
  exact (τ.naturality e.hom).symm

end HigherToposTheory.SingularCochainSheaf

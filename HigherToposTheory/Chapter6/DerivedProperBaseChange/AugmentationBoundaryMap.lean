module

public import HigherToposTheory.Chapter6.SingularCochainSheafComparison
public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalOrdinary
public import Mathlib.Topology.Sheaves.Functors

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalOrdinary
import all HigherToposTheory.Chapter6.SingularCochainSheaf
import all HigherToposTheory.Chapter7.FlasqueInjectives
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Ordinary singular cochain restriction across the closed boundary

Private comparison artifact for HTT Remark 6.5.4.3, printed pp. 682–683.
It uses the actual singular-cochain sheaves and raw section comparison at
candidate fdf6d1d9773fc2358a54b77ce8c241b31753a6e4.
The sheafification adjunction constructs the cochain map into the direct
image and proves the two squares for the augmentation and the raw cochains.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open TopologicalSpace

namespace HigherToposTheory.SingularCochainSheaf

universe u
variable {A X : TopCat.{u}}

/-- The map from the preimage of an open to that open. -/
def preimageOpenMap (f : A ⟶ X) (U : Opens X) :
    (Opens.toTopCat A).obj ((Opens.map f).obj U) ⟶ (Opens.toTopCat X).obj U :=
  TopCat.ofHom ⟨fun x ↦ ⟨f x.val, x.property⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem preimageOpenMap_naturality (f : A ⟶ X) {U V : Opens X} (i : U ⟶ V) :
    (Opens.toTopCat A).map ((Opens.map f).map i) ≫ preimageOpenMap f V =
      preimageOpenMap f U ≫ (Opens.toTopCat X).map i := by
  ext x
  rfl

local instance rawDirectImage_additive (f : A ⟶ X) :
    (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).Additive where
  map_add := by intros; rfl

local instance sheafDirectImage_additive (f : A ⟶ X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The raw cochain map to the direct image is the actual pullback of
singular cochains along the map on each preimage open. -/
def rawCochainDirectImageMap (f : A ⟶ X) :
    presheafComplex X ⟶
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℕ)).obj
        (presheafComplex A) where
  f n :=
    { app U := (cochainFunctor.map (preimageOpenMap f U.unop).op).f n
      naturality U V i := by
        have h := preimageOpenMap_naturality f i.unop
        change ((cochainFunctor.map ((Opens.toTopCat X).map i.unop).op).f n) ≫
            (cochainFunctor.map (preimageOpenMap f V.unop).op).f n =
          (cochainFunctor.map (preimageOpenMap f U.unop).op).f n ≫
            (cochainFunctor.map ((Opens.toTopCat A).map ((Opens.map f).map i.unop)).op).f n
        rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← Functor.map_comp,
          ← Functor.map_comp, ← op_comp, ← op_comp, h] }
  comm' i j _ := by
    apply NatTrans.ext
    funext U
    exact (cochainFunctor.map (preimageOpenMap f U.unop).op).comm i j

private abbrev rawPush (f : A ⟶ X) := TopCat.Presheaf.pushforward AddCommGrpCat.{u} f
private abbrev shPush (f : A ⟶ X) := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
private abbrev shfy (X : TopCat.{u}) :=
  presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
private abbrev shAdj (X : TopCat.{u}) :=
  sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}

private def rawMapToSheaf (f : A ⟶ X) (n : ℕ) :
    (presheafComplex X).X n ⟶ ((shPush f).obj ((sheafComplex A).X n)).obj :=
  (rawCochainDirectImageMap f).f n ≫
    (rawPush f).map ((shAdj A).unit.app ((presheafComplex A).X n))

set_option backward.isDefEq.respectTransparency false in
/-- The actual sheafified singular cochain map into the direct image,
obtained from the ordinary presheaf map by the sheafification adjunction. -/
def sheafCochainDirectImageMap (f : A ⟶ X) :
    sheafComplex X ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex
      (.up ℕ)).obj (sheafComplex A) := by
  refine { f n := ((shAdj X).homEquiv _ _).symm (rawMapToSheaf f n), comm' := ?_ }
  intro i j _
  symm
  change (shfy X).map ((presheafComplex X).d i j) ≫
      ((shAdj X).homEquiv ((presheafComplex X).X j) ((shPush f).obj ((sheafComplex A).X j))).symm
        (rawMapToSheaf f j) =
    ((shAdj X).homEquiv ((presheafComplex X).X i) ((shPush f).obj ((sheafComplex A).X i))).symm
      (rawMapToSheaf f i) ≫
      (shPush f).map ((shfy A).map ((presheafComplex A).d i j))
  apply ((shAdj X).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (presheafComplex X).d i j ≫ rawMapToSheaf f j =
    rawMapToSheaf f i ≫ (rawPush f).map (((shfy A).map ((presheafComplex A).d i j)).hom)
  dsimp only [rawMapToSheaf]
  rw [← Category.assoc, ← (rawCochainDirectImageMap f).comm, Category.assoc, Category.assoc]
  change (rawCochainDirectImageMap f).f i ≫ (rawPush f).map ((presheafComplex A).d i j) ≫
      (rawPush f).map ((shAdj A).unit.app ((presheafComplex A).X j)) =
    (rawCochainDirectImageMap f).f i ≫
      (rawPush f).map ((shAdj A).unit.app ((presheafComplex A).X i)) ≫
      (rawPush f).map ((shfy A).map ((presheafComplex A).d i j)).hom
  rw [← (rawPush f).map_comp, ← (rawPush f).map_comp]
  exact congrArg (fun g ↦ (rawCochainDirectImageMap f).f i ≫ (rawPush f).map g)
    ((shAdj A).unit.naturality ((presheafComplex A).d i j))

/-- The restriction of the stock constant sheaf, induced by the identity on
the constant presheaf and the sheafification unit on the source space. -/
def constantSheafDirectImageMap (f : A ⟶ X) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u} ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj
        ((constantSheaf (Opens.grothendieckTopology A) AddCommGrpCat.{u}).obj integers.{u}) := by
  let C := (shfy A).obj (constantIntegerPresheaf A)
  exact ((shAdj X).homEquiv (constantIntegerPresheaf X) ((shPush f).obj C)).symm
    ((rawPush f).map ((shAdj A).unit.app (constantIntegerPresheaf A)))

private theorem presheafAugmentationDirectImage (f : A ⟶ X) :
    presheafAugmentZero X ≫ (rawCochainDirectImageMap f).f 0 =
      (rawPush f).map (presheafAugmentZero A) := by
  apply NatTrans.ext
  funext U
  exact augmentZero_naturality (preimageOpenMap f U.unop)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of singular cochain sheaves commutes with the canonical
restriction of the stock constant sheaf, before applying derived sections. -/
theorem sheafAugmentationDirectImage (f : A ⟶ X) :
    sheafAugmentZero X ≫ (sheafCochainDirectImageMap f).f 0 =
      constantSheafDirectImageMap f ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map (sheafAugmentZero A) := by
  let C := (shfy A).obj (constantIntegerPresheaf A)
  let D := (shPush f).obj ((sheafComplex A).X 0)
  let e := (shAdj X).homEquiv (constantIntegerPresheaf X) D
  apply e.injective
  change e ((shfy X).map (presheafAugmentZero X) ≫
    ((shAdj X).homEquiv ((presheafComplex X).X 0) D).symm (rawMapToSheaf f 0)) =
      e (((shAdj X).homEquiv (constantIntegerPresheaf X) ((shPush f).obj C)).symm
        ((rawPush f).map ((shAdj A).unit.app (constantIntegerPresheaf A))) ≫
          (shPush f).map ((shfy A).map (presheafAugmentZero A)))
  dsimp only [e]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only [rawMapToSheaf]
  rw [← Category.assoc, presheafAugmentationDirectImage]
  change (rawPush f).map (presheafAugmentZero A) ≫
      (rawPush f).map ((shAdj A).unit.app ((presheafComplex A).X 0)) =
    (rawPush f).map ((shAdj A).unit.app (constantIntegerPresheaf A)) ≫
      (rawPush f).map ((shfy A).map (presheafAugmentZero A)).hom
  rw [← (rawPush f).map_comp, ← (rawPush f).map_comp]
  exact (rawPush f).congr_map ((shAdj A).unit.naturality (presheafAugmentZero A))

/-- The constant-sheaf restriction as a map of one-term complexes. -/
def constantCochainDirectImageMap (f : A ⟶ X) :
    (CochainComplex.single₀ _).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u}) ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℕ)).obj
        ((CochainComplex.single₀ _).obj
          ((constantSheaf (Opens.grothendieckTopology A) AddCommGrpCat.{u}).obj integers.{u})) :=
  (CochainComplex.single₀ _).map (constantSheafDirectImageMap f) ≫
    ((singleMapHomologicalComplex (shPush f) (.up ℕ) 0).inv.app _)

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation square commutes as an equation of cochain maps. -/
theorem sheafCochainAugmentationDirectImage (f : A ⟶ X) :
    sheafAugmentation X ≫ sheafCochainDirectImageMap f =
      constantCochainDirectImageMap f ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex
          (.up ℕ)).map (sheafAugmentation A) := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, constantCochainDirectImageMap,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀_map_f_zero, sheafAugmentation, HomologicalComplex.mkHomFromSingle_f]
  change sheafAugmentZero X ≫ (sheafCochainDirectImageMap f).f 0 =
    (constantSheafDirectImageMap f ≫ (shPush f).map (𝟙 _)) ≫
      (shPush f).map (𝟙 _ ≫ sheafAugmentZero A)
  simp only [Category.id_comp]
  exact sheafAugmentationDirectImage f

/-- On every open, the raw-to-sheaf comparison commutes with pullback of
cochains along the preimage-open map. This includes the closed boundary
inclusion and uses the sheafification unit on both opens. -/
theorem sheafificationUnit_directImage (f : A ⟶ X) (U : Opens X) (n : ℕ) :
    ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).unit.app
      ((presheafComplex X).X n)).app (op U) ≫
        ((sheafCochainDirectImageMap f).f n).hom.app (op U) =
      (cochainFunctor.map (preimageOpenMap f U).op).f n ≫
        ((sheafificationAdjunction (Opens.grothendieckTopology A) AddCommGrpCat.{u}).unit.app
          ((presheafComplex A).X n)).app (op ((Opens.map f).obj U)) := by
  let P := (presheafComplex X).X n
  let Q := (shPush f).obj ((sheafComplex A).X n)
  have h := (shAdj X).homEquiv_unit P Q
    (((shAdj X).homEquiv P Q).symm (rawMapToSheaf f n))
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg (fun t : P ⟶ Q.obj ↦ t.app (op U)) h).symm

/-- Restriction on sections of the singular cochain sheaves along the
preimage-open map. -/
def sectionDirectImageMap (f : A ⟶ X) (U : Opens X) :
    (sectionComplex X).obj (op U) ⟶ (sectionComplex A).obj (op ((Opens.map f).obj U)) where
  f n := ((sheafCochainDirectImageMap f).f n).hom.app (op U)
  comm' i j _ := congrArg (fun η ↦ η.hom.app (op U)) ((sheafCochainDirectImageMap f).comm i j)

/-- The sibling's comparison from raw to sheafified sections commutes with
the actual pullback from an ambient open to the open in a closed subspace. -/
theorem sectionComparison_preimageOpen (f : A ⟶ X) (U : Opens X) :
    (sectionComparison X).app (op U) ≫ sectionDirectImageMap f U =
      cochainFunctor.map (preimageOpenMap f U).op ≫
        (sectionComparison A).app (op ((Opens.map f).obj U)) := by
  ext n : 1
  exact sheafificationUnit_directImage f U n

section BookCoefficient

open ResolutionGlobalSections DerivedProperBaseChange OpenExtensionByZero

private abbrev adj(X : TopCat.{0}) :=
  sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}

private theorem ordinaryEvaluation_is_unitAtTop (X : TopCat.{0}) (F : X.Sheaf AddCommGrpCat.{0})
    (f : ordinaryCoefficient X ⟶ F) :
    ordinaryEvaluation X F f =
      (((adj X).homEquiv (constantIntegerPresheaf X) F f).app (op ⊤)) (ULift.up 1) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stockConstantRestriction_evaluation {A X : TopCat.{0}} (f : A ⟶ X) :
    ordinaryEvaluation X _ (constantSheafDirectImageMap f) =
      ordinaryEvaluation A _ (𝟙 (ordinaryCoefficient A)) := by
  rw [ordinaryEvaluation_is_unitAtTop, ordinaryEvaluation_is_unitAtTop]
  change (((adj X).homEquiv (constantIntegerPresheaf X)
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj (ordinaryCoefficient A))).toFun
        (((adj X).homEquiv _ _).symm ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).map
          ((adj A).unit.app (constantIntegerPresheaf A))))).app (op ⊤) (ULift.up 1) =
    (((adj A).homEquiv (constantIntegerPresheaf A) (ordinaryCoefficient A) (𝟙 _)).app (op ⊤))
      (ULift.up 1)
  rw [Equiv.toFun_as_coe, Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
    CategoryTheory.Functor.map_id]
  simp only [NatTrans.comp_app, NatTrans.id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The Book coefficient isomorphism identifies literal boundary restriction
with the stock constant-sheaf map given by sheafification. -/
theorem ordinaryBoundaryRestriction_coefficientIso {X : TopCat.{0}} (V : Opens X) :
    ordinaryBoundaryRestriction V ≫ (boundaryDirectImage V).map
      (ordinaryIntegerCoefficientIso (boundarySpace V)).hom =
      (ordinaryIntegerCoefficientIso X).hom ≫ constantSheafDirectImageMap (boundaryInclusion V) := by
  let e := ordinaryIntegerCoefficientIso X
  let eA := ordinaryIntegerCoefficientIso (boundarySpace V)
  let g := e.inv ≫ ordinaryBoundaryRestriction V ≫ (boundaryDirectImage V).map eA.hom
  have hg : e.hom ≫ g = ordinaryBoundaryRestriction V ≫ (boundaryDirectImage V).map eA.hom := by
    simp [g]
  have heq : g = constantSheafDirectImageMap (boundaryInclusion V) := by
    apply (ordinaryEvaluation X _).injective
    rw [stockConstantRestriction_evaluation, ← ordinaryIntegerCoefficientIso_evaluate X,
      ← ordinaryIntegerCoefficientIso_evaluate (boundarySpace V), hg]
    change eA.hom.hom.app (op ⊤)
      (boundaryRestrictLinear (ULift.{0} ℤ) V ⊤ (unitSection (ULift.{0} ℤ) ⊤)) =
        (eA.hom ≫ 𝟙 _).hom.app (op ⊤) (ordinaryLocallyConstantUnit ⊤)
    rw [Category.comp_id]
    congr 1
  exact hg.symm.trans (congrArg (fun h ↦ e.hom ≫ h) heq)

end BookCoefficient

end HigherToposTheory.SingularCochainSheaf

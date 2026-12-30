module

import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.UnitInterval

/-!
# Direct image on K-injective models

The represented direct image for HTT Remark 6.5.4.3 (printed pp. 682–683).
The underlying functors are the actual inverse and direct images of abelian sheaves.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage

noncomputable section

universe u

abbrev AbSh (X : TopCat.{u}) := X.Sheaf AddCommGrpCat.{u}

local instance inverseImage_preservesFiniteLimits {X Y : TopCat.{u}} (f : X ⟶ Y) :
    CategoryTheory.Limits.PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  unfold TopCat.Sheaf.pullback
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

local instance inverseImage_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance directImage_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
  Functor.additive_of_preserves_binary_products _

section LiftAdjunction

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]

/-- The adjunction on complexes uses the original unit and counit in each degree. -/
def complexAdjunction (a : L ⊣ R) {ι : Type*} (c : ComplexShape ι) :
    L.mapHomologicalComplex c ⊣ R.mapHomologicalComplex c where
  unit := a.unit.mapHomologicalComplex c
  counit := a.counit.mapHomologicalComplex c
  left_triangle_components K := by
    ext n
    exact a.left_triangle_components (K.X n)
  right_triangle_components K := by
    ext n
    exact a.right_triangle_components (K.X n)

/-- The same unit and counit, taken modulo homotopy. -/
def homotopyAdjunction (a : L ⊣ R) {ι : Type*} (c : ComplexShape ι) :
    L.mapHomotopyCategory c ⊣ R.mapHomotopyCategory c where
  unit := Quotient.natTransLift _ (Functor.whiskerRight (complexAdjunction a c).unit
    (HomotopyCategory.quotient C c))
  counit := Quotient.natTransLift _ (Functor.whiskerRight (complexAdjunction a c).counit
    (HomotopyCategory.quotient D c))
  left_triangle_components K := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    exact ((HomotopyCategory.quotient D c).congr_map
      ((complexAdjunction a c).left_triangle_components K)).trans (CategoryTheory.Functor.map_id _ _)
  right_triangle_components K := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    exact ((HomotopyCategory.quotient C c).congr_map
      ((complexAdjunction a c).right_triangle_components K)).trans (CategoryTheory.Functor.map_id _ _)

end LiftAdjunction

section KInjective

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
  [CategoryTheory.Limits.PreservesFiniteLimits L] [CategoryTheory.Limits.PreservesFiniteColimits L]

private theorem map_acyclic (K : CochainComplex C ℤ) (hK : K.Acyclic) :
    ((L.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff]
  exact ((HomologicalComplex.exactAt_iff _ _).mp (hK n)).map L

/-- A right adjoint with exact additive left adjoint preserves K-injectivity. -/
theorem rightAdjoint_isKInjective (a : L ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((R.mapHomologicalComplex (.up ℤ)).obj I) := by
  constructor
  intro K φ hK
  let Qc := HomotopyCategory.quotient C (.up ℤ)
  let Qd := HomotopyCategory.quotient D (.up ℤ)
  let adj := homotopyAdjunction a (.up ℤ)
  let e := (adj.homEquiv (Qc.obj K) (Qd.obj I)).symm
  obtain ⟨ψ, hψ⟩ := Qd.map_surjective (e (Qc.map φ))
  have hψzero : Qd.map ψ = 0 := by
    rw [← Qd.map_zero]
    exact HomotopyCategory.eq_of_homotopy _ _
      (CochainComplex.IsKInjective.homotopyZero ψ (map_acyclic K hK))
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply e.injective
  change e (Qc.map φ) = e (Qc.map 0)
  rw [← hψ, hψzero]
  simp [e, Adjunction.homEquiv_counit]

end KInjective

/-- Degreewise direct image of an actual K-injective complex of abelian sheaves. -/
theorem directImage_isKInjective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (I : CochainComplex (AbSh X) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj I) := by
  exact rightAdjoint_isKInjective (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f) I

section Derived

open DerivedCategory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
  [CategoryTheory.Limits.PreservesFiniteLimits L] [CategoryTheory.Limits.PreservesFiniteColimits L]

local notation "Qc" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "Qd" => HomotopyCategory.quotient D (ComplexShape.up ℤ)
local notation "Rcomplex" => R.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The ordinary counit localized from the homotopy category. -/
private def modelCounitH (a : L ⊣ R) (I : CochainComplex D ℤ) :
    L.mapDerivedCategory.obj (Qh.obj ((Qc).obj ((Rcomplex).obj I))) ⟶ Qh.obj ((Qd).obj I) :=
  L.mapDerivedCategoryFactorsh.hom.app ((Qc).obj ((Rcomplex).obj I)) ≫
    Qh.map ((homotopyAdjunction a (.up ℤ)).counit.app ((Qd).obj I))

/-- The map defining the universal arrow is the localized degreewise counit. -/
def modelCounit (a : L ⊣ R) (I : CochainComplex D ℤ) :
    L.mapDerivedCategory.obj (Q.obj ((Rcomplex).obj I)) ⟶ Q.obj I :=
  L.mapDerivedCategoryFactors.hom.app ((Rcomplex).obj I) ≫
    Q.map ((complexAdjunction a (.up ℤ)).counit.app I)

theorem modelCounit_naturality (a : L ⊣ R) {I J : CochainComplex D ℤ} (g : I ⟶ J) :
    L.mapDerivedCategory.map (Q.map ((Rcomplex).map g)) ≫ modelCounit a J =
      modelCounit a I ≫ Q.map g := by
  simp only [modelCounit, Category.assoc]
  rw [L.mapDerivedCategoryFactors_hom_naturality_assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun h ↦ L.mapDerivedCategoryFactors.hom.app ((Rcomplex).obj I) ≫ Q.map h)
    ((complexAdjunction a (.up ℤ)).counit.naturality g)

private theorem modelCounitH_comparison (a : L ⊣ R) (I : CochainComplex D ℤ) :
    modelCounitH a I ≫ (quotientCompQhIso D).hom.app I =
      L.mapDerivedCategory.map ((quotientCompQhIso C).hom.app ((Rcomplex).obj I)) ≫
        modelCounit a I := by
  have hc : (homotopyAdjunction a (.up ℤ)).counit.app ((Qd).obj I) =
      (Qd).map ((complexAdjunction a (.up ℤ)).counit.app I) := rfl
  let e := (complexAdjunction a (.up ℤ)).counit.app I
  have hq : Qh.map ((Qd).map e) ≫ (quotientCompQhIso D).hom.app I =
      (quotientCompQhIso D).hom.app ((L.mapHomologicalComplex (.up ℤ)).obj
        ((Rcomplex).obj I)) ≫ Q.map e :=
    quotientCompQhIso_hom_naturality e
  unfold modelCounitH modelCounit
  rw [hc, Category.assoc, hq, L.mapDerivedCategoryFactorsh_hom_app]
  simp [Functor.mapHomotopyCategoryFactors, Category.assoc]
  rfl

private theorem modelCounitH_bijective (a : L ⊣ R) (I : CochainComplex D ℤ)
    [I.IsKInjective] (K : HomotopyCategory C (.up ℤ)) :
    Function.Bijective (fun (φ : Qh.obj K ⟶ Qh.obj ((Qc).obj ((Rcomplex).obj I))) ↦
      L.mapDerivedCategory.map φ ≫ modelCounitH a I) := by
  let := rightAdjoint_isKInjective a I
  let e₁ := Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective K ((Rcomplex).obj I))
  let e₂ := ((homotopyAdjunction a (.up ℤ)).homEquiv K ((Qd).obj I)).symm
  let e₃ := Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective
    ((L.mapHomotopyCategory (.up ℤ)).obj K) I)
  let e₄ := Iso.homCongr (L.mapDerivedCategoryFactorsh.symm.app K) (Iso.refl (Qh.obj ((Qd).obj I)))
  have he := (e₁.symm.trans (e₂.trans (e₃.trans e₄))).bijective
  convert he using 1 <;> try rfl
  funext φ
  obtain ⟨ψ, rfl⟩ := (CochainComplex.IsKInjective.Qh_map_bijective K
    ((Rcomplex).obj I)).surjective φ
  have hinv : e₁.symm (Qh.map ψ) = ψ := e₁.symm_apply_apply ψ
  simp only [e₂, e₃, e₄, Equiv.trans_apply, hinv, Equiv.ofBijective_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Adjunction.homEquiv_counit,
    CategoryTheory.Functor.map_comp, modelCounitH, ← Category.assoc]
  exact congrArg (fun g ↦ g ≫ Qh.map
    ((homotopyAdjunction a (.up ℤ)).counit.app ((Qd).obj I)))
    (L.mapDerivedCategoryFactorsh.hom.naturality ψ)

/-- The localized direct image represents maps from the derived inverse image to the model. -/
theorem modelCounit_bijective (a : L ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective]
    (T : DerivedCategory C) :
    Function.Bijective (fun (φ : T ⟶ Q.obj ((Rcomplex).obj I)) ↦
      L.mapDerivedCategory.map φ ≫ modelCounit a I) := by
  let K := (Qh (C := C)).objPreimage T
  let e := (Qh (C := C)).objObjPreimageIso T
  let η := (quotientCompQhIso C).app ((Rcomplex).obj I)
  let ε := (quotientCompQhIso D).app I
  let e₁ := Iso.homCongr e.symm η.symm
  let e₂ := Iso.homCongr (L.mapDerivedCategory.mapIso e) ε
  have h := e₂.bijective.comp ((modelCounitH_bijective a I K).comp e₁.bijective)
  convert h using 1
  funext φ
  simp only [Function.comp_apply, e₁, e₂, Iso.homCongr_apply,
    Iso.symm_inv, Iso.symm_hom, Functor.mapIso_inv, CategoryTheory.Functor.map_comp,
    Category.assoc]
  have hcomp : modelCounitH a I ≫ ε.hom =
      L.mapDerivedCategory.map η.hom ≫ modelCounit a I := modelCounitH_comparison a I
  rw [hcomp, ← CategoryTheory.Functor.map_comp_assoc, e.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← CategoryTheory.Functor.map_comp_assoc L.mapDerivedCategory η.inv η.hom,
    η.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Derived transposition on a supplied K-injective model. Its forward map applies the
actual derived inverse image and then the localized ordinary counit. -/
def modelHomEquiv (a : L ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective]
    (T : DerivedCategory C) :
    (T ⟶ Q.obj ((Rcomplex).obj I)) ≃ (L.mapDerivedCategory.obj T ⟶ Q.obj I) :=
  Equiv.ofBijective _ (modelCounit_bijective a I T)

theorem modelHomEquiv_precomp (a : L ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective]
    {S T : DerivedCategory C} (g : S ⟶ T) (φ : T ⟶ Q.obj ((Rcomplex).obj I)) :
    modelHomEquiv a I S (g ≫ φ) = L.mapDerivedCategory.map g ≫ modelHomEquiv a I T φ := by
  simp [modelHomEquiv, Category.assoc]

/-- A represented value agrees with any supplied right adjunction to the same derived functor. -/
def modelIsoRightAdjoint (a : L ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective]
    {R' : DerivedCategory D ⥤ DerivedCategory C} (b : L.mapDerivedCategory ⊣ R') :
    Q.obj ((Rcomplex).obj I) ≅ R'.obj (Q.obj I) := by
  let h := b.homEquiv _ _ (modelCounit a I)
  let k := (modelHomEquiv a I _).symm (b.counit.app (Q.obj I))
  have hh : L.mapDerivedCategory.map h ≫ b.counit.app (Q.obj I) = modelCounit a I :=
    (b.homEquiv _ _).symm_apply_apply (modelCounit a I)
  have hk : L.mapDerivedCategory.map k ≫ modelCounit a I = b.counit.app (Q.obj I) :=
    (modelHomEquiv a I _).apply_symm_apply (b.counit.app (Q.obj I))
  refine ⟨h, k, ?_, ?_⟩
  · apply (modelHomEquiv a I _).injective
    change L.mapDerivedCategory.map (h ≫ k) ≫ modelCounit a I =
      L.mapDerivedCategory.map (𝟙 _) ≫ modelCounit a I
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hk, hh,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · apply (b.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hh, hk]

theorem modelIsoRightAdjoint_counit (a : L ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective]
    {R' : DerivedCategory D ⥤ DerivedCategory C} (b : L.mapDerivedCategory ⊣ R') :
    L.mapDerivedCategory.map (modelIsoRightAdjoint a I b).hom ≫ b.counit.app (Q.obj I) =
      modelCounit a I :=
  (b.homEquiv _ _).symm_apply_apply (modelCounit a I)

end Derived

attribute [local instance] HasDerivedCategory.standard

abbrev derivedInverseImage {X Y : TopCat.{u}} (f : X ⟶ Y) :
    DerivedCategory (AbSh Y) ⥤ DerivedCategory (AbSh X) :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapDerivedCategory

/-- The represented right-adjoint value on the localization of a K-injective abelian sheaf complex. -/
def directImageHomEquiv {X Y : TopCat.{u}} (f : X ⟶ Y)
    (I : CochainComplex (AbSh X) ℤ) [I.IsKInjective] (T : DerivedCategory (AbSh Y)) :
    (T ⟶ DerivedCategory.Q.obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj I)) ≃
    ((derivedInverseImage f).obj T ⟶ DerivedCategory.Q.obj I) :=
  modelHomEquiv (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f) I T

section Square

open DerivedCategory

/-- The composition of direct images is the direct image along the composite. -/
def directImageComp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{u} g ≅ TopCat.Sheaf.pushforward AddCommGrpCat.{u} (f ≫ g) :=
  Iso.refl _

variable {X S X' S' : TopCat.{u}} {p : X ⟶ S} {i : S' ⟶ S}
  {q : X' ⟶ X} {p' : X' ⟶ S'}

/-- The composition isomorphism of inverse images is conjugate to the canonical
composition isomorphism of the actual direct images. -/
def inverseImageSquare (comm : q ≫ p = p' ≫ i) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} i ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} p' ≅ TopCat.Sheaf.pullback AddCommGrpCat.{u} p ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} q :=
  (conjugateIsoEquiv ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p).comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat i).comp (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p'))).symm
    (directImageComp q p ≪≫ eqToIso (congrArg (TopCat.Sheaf.pushforward AddCommGrpCat.{u}) comm) ≪≫
      (directImageComp p' i).symm)

private def mapExactIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] {F G : C ⥤ D}
    [F.Additive] [G.Additive] [CategoryTheory.Limits.PreservesFiniteLimits F] [CategoryTheory.Limits.PreservesFiniteLimits G]
    [CategoryTheory.Limits.PreservesFiniteColimits F] [CategoryTheory.Limits.PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) Q)

/-- The derived square comparison is induced by the ordinary inverse-image comparison. -/
def derivedInverseImageSquare (comm : q ≫ p = p' ≫ i) :
    derivedInverseImage i ⋙ derivedInverseImage p' ≅
      derivedInverseImage p ⋙ derivedInverseImage q :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} i).mapDerivedCategoryCompIso (TopCat.Sheaf.pullback AddCommGrpCat.{u} p') ≪≫
    mapExactIso (inverseImageSquare comm) ≪≫
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} p).mapDerivedCategoryCompIso (TopCat.Sheaf.pullback AddCommGrpCat.{u} q)).symm

/-- Ordinary direct image applied degreewise. -/
abbrev directImageComplex {X Y : TopCat.{u}} (f : X ⟶ Y) (I : CochainComplex (AbSh X) ℤ) :
    CochainComplex (AbSh Y) ℤ :=
  ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj I

/-- Localized degreewise direct image. On the K-injective models it is the represented
right-adjoint value. -/
abbrev directImageValue {X Y : TopCat.{u}} (f : X ⟶ Y) (I : CochainComplex (AbSh X) ℤ) :
    DerivedCategory (AbSh Y) :=
  Q.obj (directImageComplex f I)

/-- A cochain map induces the map between the localized direct images. -/
abbrev directImageMap {X Y : TopCat.{u}} (f : X ⟶ Y)
    {I J : CochainComplex (AbSh X) ℤ} (g : I ⟶ J) :
    directImageValue f I ⟶ directImageValue f J :=
  Q.map (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).map g)

/-- A quasi-isomorphism from the degreewise inverse image supplies a comparison
from the derived inverse image to the chosen model. -/
def inverseImageModelIso {X Y : TopCat.{u}} (f : X ⟶ Y)
    {I : CochainComplex (AbSh Y) ℤ} {J : CochainComplex (AbSh X) ℤ}
    (g : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj I ⟶ J)
    [QuasiIso g] : (derivedInverseImage f).obj (Q.obj I) ≅ Q.obj J :=
  ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapDerivedCategoryFactors.app I) ≪≫
    asIso (Q.map g)

/-- Compare the direct-image computation with a supplied derived right adjunction. -/
def directImageValueIsoRightAdjoint {X Y : TopCat.{u}} (f : X ⟶ Y)
    (I : CochainComplex (AbSh X) ℤ) [I.IsKInjective]
    {R : DerivedCategory (AbSh X) ⥤ DerivedCategory (AbSh Y)}
    (adj : derivedInverseImage f ⊣ R) :
    directImageValue f I ≅ R.obj (Q.obj I) :=
  modelIsoRightAdjoint (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f) I adj

/-- The represented value for two successive direct images agrees with the value for the composite. -/
def directImageValueComp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (I : CochainComplex (AbSh X) ℤ) :
    directImageValue g
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj I) ≅
    directImageValue (f ≫ g) I :=
  Q.mapIso ((CategoryTheory.Functor.mapHomologicalComplexCompIso
    (directImageComp f g) (.up ℤ)).app I)

/-- The exchange component on supplied models. Its adjoint is the square comparison
followed by the pullback of the localized counit and the fibre model comparison. -/
def modelExchange (comm : q ≫ p = p' ≫ i) (I : CochainComplex (AbSh X) ℤ)
    (J : CochainComplex (AbSh X') ℤ) [J.IsKInjective]
    (model : (derivedInverseImage q).obj (Q.obj I) ⟶ Q.obj J) :
    (derivedInverseImage i).obj (directImageValue p I) ⟶ directImageValue p' J :=
  (directImageHomEquiv p' J _).symm
    ((derivedInverseImageSquare comm).hom.app (directImageValue p I) ≫
      (derivedInverseImage q).map (modelCounit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p) I) ≫ model)

theorem modelExchange_counit (comm : q ≫ p = p' ≫ i) (I : CochainComplex (AbSh X) ℤ)
    (J : CochainComplex (AbSh X') ℤ) [J.IsKInjective]
    (model : (derivedInverseImage q).obj (Q.obj I) ⟶ Q.obj J) :
    (derivedInverseImage p').map (modelExchange comm I J model) ≫
        modelCounit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p') J =
      (derivedInverseImageSquare comm).hom.app (directImageValue p I) ≫
        (derivedInverseImage q).map (modelCounit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p) I) ≫ model :=
  (directImageHomEquiv p' J _).apply_symm_apply _

/-- The represented exchange is natural for cochain maps respecting the fibre
model comparisons. -/
theorem modelExchange_naturality (comm : q ≫ p = p' ≫ i)
    {I₁ I₂ : CochainComplex (AbSh X) ℤ} {J₁ J₂ : CochainComplex (AbSh X') ℤ}
    [J₁.IsKInjective] [J₂.IsKInjective] (g : I₁ ⟶ I₂) (k : J₁ ⟶ J₂)
    (m₁ : (derivedInverseImage q).obj (Q.obj I₁) ⟶ Q.obj J₁)
    (m₂ : (derivedInverseImage q).obj (Q.obj I₂) ⟶ Q.obj J₂)
    (hm : (derivedInverseImage q).map (Q.map g) ≫ m₂ = m₁ ≫ Q.map k) :
    (derivedInverseImage i).map (directImageMap p g) ≫ modelExchange comm I₂ J₂ m₂ =
      modelExchange comm I₁ J₁ m₁ ≫ directImageMap p' k := by
  let α := (derivedInverseImageSquare comm).hom
  have hα : (derivedInverseImage p').map ((derivedInverseImage i).map (directImageMap p g)) ≫
      α.app (directImageValue p I₂) =
    α.app (directImageValue p I₁) ≫
      (derivedInverseImage q).map ((derivedInverseImage p).map (directImageMap p g)) :=
    α.naturality (directImageMap p g)
  apply (directImageHomEquiv p' J₂ _).injective
  change (derivedInverseImage p').map (_ ≫ _) ≫ modelCounit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p') J₂ =
    (derivedInverseImage p').map (_ ≫ _) ≫ modelCounit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p') J₂
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [modelExchange_counit comm I₂ J₂ m₂, modelCounit_naturality (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p') k,
    ← Category.assoc ((derivedInverseImage p').map (modelExchange comm I₁ J₁ m₁)),
    modelExchange_counit comm I₁ J₁ m₁]
  change _ ≫ α.app (directImageValue p I₂) ≫ _ =
    (α.app (directImageValue p I₁) ≫ _ ≫ _) ≫ _
  rw [← Category.assoc _ (α.app (directImageValue p I₂)), hα]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc,
    modelCounit_naturality (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p) g,
    CategoryTheory.Functor.map_comp, Category.assoc, hm]

/-- With supplied right adjunctions, the represented exchange is the corresponding
component of the derived mate, transported to the two models. -/
theorem modelExchange_eq_mate (comm : q ≫ p = p' ≫ i) (I : CochainComplex (AbSh X) ℤ)
    [I.IsKInjective] (J : CochainComplex (AbSh X') ℤ) [J.IsKInjective]
    (model : (derivedInverseImage q).obj (Q.obj I) ⟶ Q.obj J)
    {Rp : DerivedCategory (AbSh X) ⥤ DerivedCategory (AbSh S)}
    {Rp' : DerivedCategory (AbSh X') ⥤ DerivedCategory (AbSh S')}
    (adjP : derivedInverseImage p ⊣ Rp) (adjP' : derivedInverseImage p' ⊣ Rp') :
    modelExchange comm I J model ≫ (modelIsoRightAdjoint (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p') J adjP').hom =
      (derivedInverseImage i).map (modelIsoRightAdjoint (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p) I adjP).hom ≫
        (mateEquiv adjP adjP' (derivedInverseImageSquare comm).hom).app (Q.obj I) ≫
        Rp'.map model := by
  let α := (derivedInverseImageSquare comm).hom
  let e := modelIsoRightAdjoint (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p) I adjP
  let mate := mateEquiv adjP adjP' α
  have hmate : (derivedInverseImage p').map (mate.app (Q.obj I)) ≫
      adjP'.counit.app ((derivedInverseImage q).obj (Q.obj I)) =
    α.app (Rp.obj (Q.obj I)) ≫ (derivedInverseImage q).map (adjP.counit.app (Q.obj I)) :=
    mateEquiv_counit adjP adjP' α (Q.obj I)
  have hα : (derivedInverseImage p').map ((derivedInverseImage i).map e.hom) ≫
      α.app (Rp.obj (Q.obj I)) =
    α.app (directImageValue p I) ≫
      (derivedInverseImage q).map ((derivedInverseImage p).map e.hom) :=
    α.naturality e.hom
  apply (adjP'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [modelIsoRightAdjoint_counit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p') J adjP',
    modelExchange_counit comm I J model]
  change _ = (derivedInverseImage p').map ((derivedInverseImage i).map e.hom) ≫
    (derivedInverseImage p').map (mate.app (Q.obj I)) ≫
      (derivedInverseImage p').map (Rp'.map model) ≫ adjP'.counit.app (Q.obj J)
  have hmodel : (derivedInverseImage p').map (Rp'.map model) ≫ adjP'.counit.app (Q.obj J) =
      adjP'.counit.app ((derivedInverseImage q).obj (Q.obj I)) ≫ model :=
    adjP'.counit.naturality model
  rw [hmodel, ← Category.assoc ((derivedInverseImage p').map (mate.app (Q.obj I))),
    hmate, Category.assoc, ← Category.assoc
      ((derivedInverseImage p').map ((derivedInverseImage i).map e.hom)), hα,
    Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    modelIsoRightAdjoint_counit (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat p) I adjP]

open HigherToposTheory in
/-- The equation of the proper square used in the paper witness on Hub #4003. -/
theorem properSquare_comm :
    TopCat.ofHom properBaseChangeFiberIncl.{u} ≫ TopCat.ofHom properBaseChangeProj.{u} =
      TopCat.ofHom properBaseChangeFiberProj.{u} ≫ TopCat.ofHom properBaseChangeZeroIncl.{u} := by
  ext1 w
  exact properBaseChange_comm w

open HigherToposTheory in
/-- The represented exchange component for the original Hilbert-cube proper projection. -/
def properSquareExchange (I : CochainComplex (AbSh (TopCat.of TotalSpaceU.{u})) ℤ)
    (J : CochainComplex (AbSh (TopCat.of HilbertCubeU.{u})) ℤ) [J.IsKInjective]
    (model : (derivedInverseImage (TopCat.ofHom properBaseChangeFiberIncl)).obj (Q.obj I) ⟶
      Q.obj J) :
    (derivedInverseImage (TopCat.ofHom properBaseChangeZeroIncl)).obj
      (directImageValue (TopCat.ofHom properBaseChangeProj) I) ⟶
    directImageValue (TopCat.ofHom properBaseChangeFiberProj) J :=
  modelExchange properSquare_comm I J model

end Square

end

end HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage

module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

import all HigherToposTheory.Chapter7.FlasqueInjectives
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Ordinary sections on the closed side of a cubical pair

We push an ordinary abelian injective resolution on the closed complement
into the ambient space. Evaluating the resulting resolution on an ambient
open is evaluation on its literal intersection with the complement.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open HigherToposTheory.OpenExtensionByZero

namespace HigherToposTheory.DerivedProperBaseChange

universe u

variable {X : TopCat.{u}}

/-- Pushforward along the actual inclusion of the closed complement. -/
abbrev boundaryDirectImage (V : Opens X) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} (boundaryInclusion V)

local instance ordinaryPushforward_additive {Y : TopCat.{u}} (f : Y ⟶ X) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive := by
  let : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

local instance boundaryDirectImage_additive (V : Opens X) :
    (boundaryDirectImage V).Additive :=
  ordinaryPushforward_additive (boundaryInclusion V)

local instance ordinaryBoundaryPushforward_preservesFiniteLimits (V : Opens X) :
    PreservesFiniteLimits (boundaryDirectImage V) :=
  letI : (boundaryDirectImage V).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      (boundaryInclusion V)).isRightAdjoint
  inferInstance

private theorem ordinaryPullback_preservesFiniteLimits {Y : TopCat.{u}} (f : Y ⟶ X) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  unfold TopCat.Sheaf.pullback
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

private theorem boundaryDirectImage_epi (V : Opens X)
    {F G : (boundarySpace V).Sheaf AddCommGrpCat.{u}} (f : F ⟶ G) [Epi f] :
    Epi ((boundaryDirectImage V).map f) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  have lifts := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance)
  intro U s x hx
  by_cases hxV : x ∈ V
  · let U' := U ⊓ V
    have hempty : boundaryOpen V U' = ⊥ := by
      ext y
      exact ⟨fun h ↦ y.property h.2, False.elim⟩
    refine ⟨U', inf_le_left, ⟨0, ?_⟩, ⟨hx, hxV⟩⟩
    have hzero : IsZero (G.obj.obj (op (boundaryOpen V U'))) :=
      (G.isTerminalOfEqEmpty hempty).isZero
    exact (AddCommGrpCat.subsingleton_of_isZero hzero).elim _ _
  · let y : boundarySpace V := ⟨x, hxV⟩
    obtain ⟨B, hB, lift, hyB⟩ := lifts (boundaryOpen V U) s y hx
    obtain ⟨O, hO, hOB⟩ := isOpen_induced_iff.mp B.isOpen
    let U' : Opens X := ⟨(U : Set X) ∩ O, U.isOpen.inter hO⟩
    have hU' : U' ≤ U := inter_subset_left
    have hyO : x ∈ O := show y ∈ Subtype.val ⁻¹' O from hOB.symm ▸ hyB
    have he : boundaryOpen V U' = B := by
      ext z
      change (z.val ∈ U ∧ z.val ∈ O) ↔ z ∈ B
      rw [show (z.val ∈ O) = (z ∈ B) from congrArg (z ∈ ·) hOB]
      exact ⟨And.right, fun hz ↦ ⟨hB hz, hz⟩⟩
    refine ⟨U', hU', ?_, ⟨hx, hyO⟩⟩
    change ∃ t, f.hom.app (op (boundaryOpen V U')) t =
      G.obj.map (homOfLE (show boundaryOpen V U' ≤ boundaryOpen V U from fun _ hz ↦ hz.1)).op s
    subst B
    exact lift

/-- A closed-complement direct image is exact. -/
theorem boundaryDirectImage_preservesHomology (V : Opens X) :
    (boundaryDirectImage V).PreservesHomology := by
  apply ((boundaryDirectImage V).exact_tfae.out 1 3).mp
  intro S hS
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Mono ((S.map (boundaryDirectImage V)).f) :=
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (boundaryInclusion V)).map_mono S.f
  have : Epi ((S.map (boundaryDirectImage V)).g) := boundaryDirectImage_epi V S.g
  exact ⟨(S.map (boundaryDirectImage V)).exact_of_f_is_kernel
    (isLimitForkMapOfIsLimit'
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (boundaryInclusion V)) S.zero hS.fIsKernel)⟩

/-- Pushing a resolution from the boundary gives an injective resolution
of its ordinary direct image. -/
def boundaryDirectImageResolution (V : Opens X)
    {F : (boundarySpace V).Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) :
    InjectiveResolution ((boundaryDirectImage V).obj F) := by
  let P := boundaryDirectImage V
  letI : P.Additive := boundaryDirectImage_additive V
  letI := ordinaryPullback_preservesFiniteLimits (boundaryInclusion V)
  letI : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (boundaryInclusion V))
  letI : P.PreservesHomology := boundaryDirectImage_preservesHomology V
  let M := P.mapHomologicalComplex (ComplexShape.up ℕ)
  letI : QuasiIso (M.map I.ι) := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι P
  exact {
    cocomplex := M.obj I.cocomplex
    ι := ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℕ) 0).inv.app F)
      ≫ M.map I.ι
    injective := fun n ↦ P.injective_obj_of_injective (I.injective n) }

section BoundarySections

variable {Y : TopCat.{0}}

/-- Sections of the pushed resolution are literally sections on the relative open. -/
def boundaryResolutionSectionsIso (V U : Opens Y)
    {F : (boundarySpace V).Sheaf AddCommGrpCat.{0}} (I : InjectiveResolution F) :
    ((abelianOpenSections U).mapHomologicalComplex (.up ℕ)).obj
        (boundaryDirectImageResolution V I).cocomplex ≅
      ((abelianOpenSections (boundaryOpen V U)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
  Iso.refl _

/-- The locally constant integer coefficient in ordinary abelian sheaves. -/
abbrev ordinaryIntegerCoefficient (Y : TopCat.{0}) : Y.Sheaf AddCommGrpCat.{0} :=
  (FlasqueCohomology.liftedIntegerSheafEquivalence Y).inverse.obj (sheaf (ULift.{0} ℤ) ⊤)

/-- The abelian version of the literal restriction into the boundary direct image. -/
def ordinaryBoundaryRestriction (V : Opens Y) :
    ordinaryIntegerCoefficient Y ⟶
      (boundaryDirectImage V).obj (ordinaryIntegerCoefficient (boundarySpace V)) :=
  (FlasqueCohomology.liftedIntegerSheafEquivalence Y).inverse.map
    (boundaryRestriction (ULift.{0} ℤ) V)

/-- A map between the chosen ordinary resolutions extending restriction of
the locally constant coefficient. -/
def boundaryRestrictionResolution (V : Opens Y)
    (I : InjectiveResolution (ordinaryIntegerCoefficient Y))
    (J : InjectiveResolution (ordinaryIntegerCoefficient (boundarySpace V))) :
    InjectiveResolution.Hom I (boundaryDirectImageResolution V J)
      (ordinaryBoundaryRestriction V) where
  hom := InjectiveResolution.desc (ordinaryBoundaryRestriction V) _ _
  ι_f_zero_comp_hom_f_zero := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun f ↦ f.f 0)
      (InjectiveResolution.desc_commutes (ordinaryBoundaryRestriction V)
        (boundaryDirectImageResolution V J) I)

/-- A cochain model for the restriction arrow from the ambient open to its
intersection with the closed complement. -/
def boundaryResolutionRestriction (V U : Opens Y)
    (I : InjectiveResolution (ordinaryIntegerCoefficient Y))
    (J : InjectiveResolution (ordinaryIntegerCoefficient (boundarySpace V))) :
    ((abelianOpenSections U).mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶
      ((abelianOpenSections (boundaryOpen V U)).mapHomologicalComplex (.up ℕ)).obj J.cocomplex :=
  ((abelianOpenSections U).mapHomologicalComplex (.up ℕ)).map
    (boundaryRestrictionResolution V I J).hom

/-- Restriction of the actual section complexes along an inclusion of opens. -/
def ordinarySectionComplexRestriction {U U' : Opens Y} (h : U' ≤ U)
    (K : CochainComplex (Y.Sheaf AddCommGrpCat.{0}) ℕ) :
    ((abelianOpenSections U).mapHomologicalComplex (.up ℕ)).obj K ⟶
      ((abelianOpenSections U').mapHomologicalComplex (.up ℕ)).obj K :=
  (NatTrans.mapHomologicalComplex
    ((CategoryTheory.sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map
      (homOfLE h).op) (.up ℕ)).app K

/-- The cochain model of the boundary arrow commutes with shrinking the
ambient open, and the bottom restriction is the literal one on the boundary. -/
theorem boundaryResolutionRestriction_natural (V : Opens Y) {U U' : Opens Y} (h : U' ≤ U)
    (I : InjectiveResolution (ordinaryIntegerCoefficient Y))
    (J : InjectiveResolution (ordinaryIntegerCoefficient (boundarySpace V))) :
    boundaryResolutionRestriction V U I J ≫
        ordinarySectionComplexRestriction ((Opens.map (boundaryInclusion V)).monotone h)
          J.cocomplex =
      ordinarySectionComplexRestriction h I.cocomplex ≫ boundaryResolutionRestriction V U' I J := by
  ext n : 1
  let g := (boundaryRestrictionResolution V I J).hom.f n
  change g.hom.app (op U) ≫
      (J.cocomplex.X n).obj.map (homOfLE ((Opens.map (boundaryInclusion V)).monotone h)).op =
    (I.cocomplex.X n).obj.map (homOfLE h).op ≫ g.hom.app (op U')
  exact (g.hom.naturality (homOfLE h).op).symm

end BoundarySections

section BoundaryTriangle

open DerivedCategory Pretriangulated

variable {Y : TopCat.{0}}

local instance sheafDerivedCategory (Y : TopCat.{0}) :
    HasDerivedCategory.{1} (Y.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _

local instance groupDerivedCategory : HasDerivedCategory.{1} AddCommGrpCat.{0} :=
  HasDerivedCategory.standard _

local instance integerInverse_additive (Y : TopCat.{0}) :
    (FlasqueCohomology.liftedIntegerSheafEquivalence Y).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The short exact sequence for the original supported integer coefficient,
transported to ordinary abelian sheaves. -/
@[expose] def ordinaryBoundarySequence (V : Opens Y) : ShortComplex (Y.Sheaf AddCommGrpCat.{0}) :=
  let G := (FlasqueCohomology.liftedIntegerSheafEquivalence Y).inverse
  ShortComplex.mk (G.map (includeSupport (ULift.{0} ℤ) V)) (ordinaryBoundaryRestriction V)
    (by
      unfold ordinaryBoundaryRestriction
      exact ((boundaryShortComplex (ULift.{0} ℤ) V).map G).zero)

theorem ordinaryBoundarySequence_shortExact (V : Opens Y) :
    (ordinaryBoundarySequence V).ShortExact :=
  (boundaryShortComplex_shortExact (ULift.{0} ℤ) V).map_of_exact _

/-- The ordinary short exact sequence induces a triangle in the bounded-below
derived category, using the connecting map of that same sequence. -/
@[expose] def ordinaryBoundaryTriangle (V : Opens Y) :
    Triangle (DerivedCategory.Plus (Y.Sheaf AddCommGrpCat.{0})) :=
  let S := ordinaryBoundarySequence V
  let inc : DerivedCategory.Plus (Y.Sheaf AddCommGrpCat.{0}) ⥤ _ := DerivedCategory.Plus.ι
  let e := DerivedCategory.Plus.singleFunctorιIso (Y.Sheaf AddCommGrpCat.{0}) 0
  Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor _ 0).map S.g)
    (inc.preimage (e.hom.app S.X₃ ≫ (ordinaryBoundarySequence_shortExact V).singleδ ≫
      (e.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
      (inc.commShiftIso (1 : ℤ)).inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj S.X₁)))

theorem ordinaryBoundaryTriangle_distinguished (V : Opens Y) :
    ordinaryBoundaryTriangle V ∈ distTriang (DerivedCategory.Plus (Y.Sheaf AddCommGrpCat.{0})) := by
  change DerivedCategory.Plus.ι.mapTriangle.obj (ordinaryBoundaryTriangle V) ∈
    distTriang (DerivedCategory (Y.Sheaf AddCommGrpCat.{0}))
  let e := DerivedCategory.Plus.singleFunctorιIso (Y.Sheaf AddCommGrpCat.{0}) 0
  refine isomorphic_distinguished _ (ordinaryBoundarySequence_shortExact V).singleTriangle_distinguished
    _ (Triangle.isoMk _ _ (e.app _) (e.app _) (e.app _) ?_ ?_ ?_)
  · exact e.hom.naturality (ordinaryBoundarySequence V).f
  · exact e.hom.naturality (ordinaryBoundarySequence V).g
  · simp only [Functor.mapTriangle_obj, ordinaryBoundaryTriangle, Triangle.mk_mor₃, Category.assoc]
    let S := ordinaryBoundarySequence V
    let inc : DerivedCategory.Plus (Y.Sheaf AddCommGrpCat.{0}) ⥤ _ := DerivedCategory.Plus.ι
    let a := (DerivedCategory.Plus.singleFunctor _ 0).obj S.X₁
    let δ := (ordinaryBoundarySequence_shortExact V).singleδ
    change inc.map (inc.preimage (e.hom.app S.X₃ ≫ δ ≫ (e.inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
      (inc.commShiftIso (1 : ℤ)).inv.app a)) ≫ (inc.commShiftIso (1 : ℤ)).hom.app a ≫
        (e.hom.app S.X₁)⟦(1 : ℤ)⟧' = e.hom.app S.X₃ ≫ δ
    simp only [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The actual right-derived sections of the supported coefficient, the
constant coefficient and the boundary direct image on the given open. -/
@[expose] def derivedBoundarySectionTriangle (V U : Opens Y) :
    Triangle (DerivedCategory.Plus AddCommGrpCat.{0}) :=
  (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangle.obj (ordinaryBoundaryTriangle V)

theorem derivedBoundarySectionTriangle_distinguished (V U : Opens Y) :
    derivedBoundarySectionTriangle V U ∈ distTriang (DerivedCategory.Plus AddCommGrpCat.{0}) :=
  (abelianOpenSections U).rightDerivedFunctorPlus.map_distinguished _
    (ordinaryBoundaryTriangle_distinguished V)

/-- The original resolution extended by zero, as a bounded-below cochain complex. -/
def ordinaryResolutionComplexPlus {F : Y.Sheaf AddCommGrpCat.{0}} (I : InjectiveResolution F) :
    CochainComplex.Plus (Y.Sheaf AddCommGrpCat.{0}) :=
  ⟨I.cochainComplex, ⟨0, inferInstance⟩⟩

private def resolutionSinglePlus (F : Y.Sheaf AddCommGrpCat.{0}) :
    CochainComplex.Plus (Y.Sheaf AddCommGrpCat.{0}) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj F, ⟨0, inferInstance⟩⟩

private def resolutionAugmentationIso {F : Y.Sheaf AddCommGrpCat.{0}} (I : InjectiveResolution F) :
    (DerivedCategory.Plus.singleFunctor _ 0).obj F ≅
      DerivedCategory.Plus.Q.obj (ordinaryResolutionComplexPlus I) := by
  let f : resolutionSinglePlus F ⟶ ordinaryResolutionComplexPlus I := ObjectProperty.homMk I.ι'
  have h : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) f (show QuasiIso I.ι' from inferInstance)
  exact DerivedCategory.Plus.ι.preimageIso (Iso.refl _) ≪≫ @asIso _ _ _ _ _ h

private theorem resolutionUnit_isIso (U : Opens Y)
    {F : Y.Sheaf AddCommGrpCat.{0}} (I : InjectiveResolution F) :
    IsIso ((abelianOpenSections U).rightDerivedFunctorPlusUnit.app (ordinaryResolutionComplexPlus I)) := by
  let C := Y.Sheaf AddCommGrpCat.{0}
  let K : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) I.cochainComplex
      (fun n ↦ inferInstanceAs (Injective (I.cochainComplex.X n)))
  have hK : K.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact inferInstanceAs (I.cochainComplex.IsStrictlyGE 0)
  let L : CochainComplex.Plus (InjectiveObject C) := ⟨K, ⟨0, hK⟩⟩
  exact inferInstanceAs (IsIso ((abelianOpenSections U).rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)))

/-- The right-derived section value on a sheaf in degree zero is represented
by the actual sections of any chosen injective resolution extended by zero. -/
def derivedResolutionSectionsIso (U : Opens Y)
    {F : Y.Sheaf AddCommGrpCat.{0}} (I : InjectiveResolution F) :
    DerivedCategory.Plus.Q.obj
        ((abelianOpenSections U).mapCochainComplexPlus.obj (ordinaryResolutionComplexPlus I)) ≅
      (abelianOpenSections U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F) :=
  letI := resolutionUnit_isIso U I
  asIso ((abelianOpenSections U).rightDerivedFunctorPlusUnit.app (ordinaryResolutionComplexPlus I)) ≪≫
    ((abelianOpenSections U).rightDerivedFunctorPlus.mapIso (resolutionAugmentationIso I)).symm

/-- The map of extended complexes induced by a map of injective resolutions. -/
def ordinaryResolutionComplexMap {F G : Y.Sheaf AddCommGrpCat.{0}}
    {I : InjectiveResolution F} {J : InjectiveResolution G} {f : F ⟶ G}
    (φ : InjectiveResolution.Hom I J f) :
    ordinaryResolutionComplexPlus I ⟶ ordinaryResolutionComplexPlus J :=
  ObjectProperty.homMk φ.hom'

private theorem resolutionAugmentationIso_natural {F G : Y.Sheaf AddCommGrpCat.{0}}
    {I : InjectiveResolution F} {J : InjectiveResolution G} {f : F ⟶ G}
    (φ : InjectiveResolution.Hom I J f) :
    (resolutionAugmentationIso I).hom ≫ DerivedCategory.Plus.Q.map (ordinaryResolutionComplexMap φ) =
      (DerivedCategory.Plus.singleFunctor _ 0).map f ≫ (resolutionAugmentationIso J).hom := by
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  simp only [resolutionAugmentationIso, Iso.trans_hom, Functor.map_comp,
    Functor.preimageIso_hom, Functor.map_preimage, Iso.refl_hom, Category.id_comp]
  change DerivedCategory.Q.map I.ι' ≫ DerivedCategory.Q.map φ.hom' =
    DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map f) ≫ DerivedCategory.Q.map J.ι'
  rw [← Functor.map_comp, ← Functor.map_comp, φ.ι'_comp_hom']

/-- The model isomorphism identifies the actual map of extended resolution
sections with the map of the bounded-below right-derived section functor. -/
theorem derivedResolutionSectionsIso_natural (U : Opens Y)
    {F G : Y.Sheaf AddCommGrpCat.{0}} {I : InjectiveResolution F}
    {J : InjectiveResolution G} {f : F ⟶ G} (φ : InjectiveResolution.Hom I J f) :
    DerivedCategory.Plus.Q.map ((abelianOpenSections U).mapCochainComplexPlus.map
        (ordinaryResolutionComplexMap φ)) ≫ (derivedResolutionSectionsIso U J).hom =
      (derivedResolutionSectionsIso U I).hom ≫ (abelianOpenSections U).rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor _ 0).map f) := by
  let R := (abelianOpenSections U).rightDerivedFunctorPlus
  let η := (abelianOpenSections U).rightDerivedFunctorPlusUnit
  let e := R.mapIso (resolutionAugmentationIso J)
  have h : R.map ((DerivedCategory.Plus.singleFunctor _ 0).map f) ≫ e.hom =
      (R.mapIso (resolutionAugmentationIso I)).hom ≫
        R.map (DerivedCategory.Plus.Q.map (ordinaryResolutionComplexMap φ)) := by
    change R.map ((DerivedCategory.Plus.singleFunctor _ 0).map f) ≫
        R.map (resolutionAugmentationIso J).hom =
      R.map (resolutionAugmentationIso I).hom ≫
        R.map (DerivedCategory.Plus.Q.map (ordinaryResolutionComplexMap φ))
    rw [← R.map_comp, ← R.map_comp, resolutionAugmentationIso_natural φ]
  apply (cancel_mono e.hom).mp
  simp only [derivedResolutionSectionsIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  change DerivedCategory.Plus.Q.map ((abelianOpenSections U).mapCochainComplexPlus.map
      (ordinaryResolutionComplexMap φ)) ≫ η.app (ordinaryResolutionComplexPlus J) ≫ e.inv ≫ e.hom =
    η.app (ordinaryResolutionComplexPlus I) ≫ (R.mapIso (resolutionAugmentationIso I)).inv ≫
      R.map ((DerivedCategory.Plus.singleFunctor _ 0).map f) ≫ e.hom
  simp only [Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  exact η.naturality (ordinaryResolutionComplexMap φ)

/-- The second leg of the derived triangle is the map represented by the
original restriction of the locally constant coefficient. -/
theorem derivedBoundarySectionTriangle_mor₂ (V U : Opens Y)
    (I : InjectiveResolution (ordinaryIntegerCoefficient Y))
    (J : InjectiveResolution (ordinaryIntegerCoefficient (boundarySpace V))) :
    DerivedCategory.Plus.Q.map ((abelianOpenSections U).mapCochainComplexPlus.map
        (ordinaryResolutionComplexMap (boundaryRestrictionResolution V I J))) ≫
      (derivedResolutionSectionsIso U (boundaryDirectImageResolution V J)).hom =
      (derivedResolutionSectionsIso U I).hom ≫ (derivedBoundarySectionTriangle V U).mor₂ :=
  derivedResolutionSectionsIso_natural U (boundaryRestrictionResolution V I J)

/-- Shifted resolution sections on a cubical open compute the shifted
supported vertex of the ordinary derived triangle. -/
def shiftedCubicalDerivedSectionsIso (n : ℕ)
    (I : InjectiveResolution (cubicalCoefficient (n + 1))) (U : Opens (CubeSpace (n + 1))) :
    DerivedCategory.Q.obj (shiftedCubicalSections n I U) ≅
      (DerivedCategory.Plus.ι.obj
        (derivedBoundarySectionTriangle (cubeInterior (n + 1)) U).obj₁)⟦(n : ℤ) + 1⟧ := by
  let F := abelianOpenSections U
  letI : F.Additive := abelianOpenSections_additive U
  let K := I.cochainComplex
  let S := (F.mapHomologicalComplex (.up ℤ)).obj K
  let k : ℤ := (n : ℤ) + 1
  exact DerivedCategory.Q.mapIso ((F.mapCochainComplexShiftIso k).app K) ≪≫
    (DerivedCategory.Q.commShiftIso k).app S ≪≫
    (shiftFunctor _ k).mapIso
      (((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{0}).app
        (F.mapCochainComplexPlus.obj (ordinaryResolutionComplexPlus I))).symm ≪≫
        DerivedCategory.Plus.ι.mapIso (derivedResolutionSectionsIso U I))

/-- The shifted cubical comparison evaluated on the preimage of the ambient open. -/
def shiftedStageDerivedSectionsIso (n : ℕ)
    (I : InjectiveResolution (cubicalCoefficient (n + 1)))
    (V : Opens (HilbertCube × unitInterval)) :
    DerivedCategory.Q.obj (shiftedStageSections n I V) ≅
      (DerivedCategory.Plus.ι.obj
        (derivedBoundarySectionTriangle (cubeInterior (n + 1))
          (Opens.comap (cubicalStage n) V)).obj₁)⟦(n : ℤ) + 1⟧ :=
  shiftedCubicalDerivedSectionsIso n I (Opens.comap (cubicalStage n) V)

end BoundaryTriangle

end HigherToposTheory.DerivedProperBaseChange

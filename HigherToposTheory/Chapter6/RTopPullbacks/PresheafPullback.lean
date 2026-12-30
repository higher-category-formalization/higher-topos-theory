module

public import HigherToposTheory.Chapter6.RTopPullbacks.SmallRexClosure
public import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
public import HigherToposTheory.Chapter5.PrintedYonedaNaturality
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
public import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
public import HigherToposTheory.Chapter6.StrictPushoutSquares
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter6.StrictPushoutSquares
import all HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import all HigherToposTheory.Chapter6.RTopPullbacks.SmallRexClosure
import all HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.CovariantDiagramLabels
import all HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.InfinityConnectiveLifting
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Pullback preservation of the covariant presheaf functor

We prove that the enriched covariant presheaf functor `covPresheafNerveFunctor : (Cat_∞^{rex})ᵒᵖ↑ ⟶ RTop`
sends every pushout square in `Cat_∞^{rex}` to a pullback square in `RTop`
(`isPullbackSquare_covPresheafNerveFunctor`), and deduce that under HTT Lemma 6.3.4.4 every cospan of
presheaf restriction geometric morphisms `Fun(B₁↑, 𝒮) ⟶ Fun(A↑, 𝒮) ← Fun(B₂↑, 𝒮)` admits a
pullback square in `RTop` (`exists_isPullbackSquare_covPresheafRestriction`).

The proof follows HTT Proposition 6.3.4.6 by representing `Hom_{RTop}(T, Fun(A↑, 𝒮))` covariantly as
`Fun^{rex}(A↑, corepTopos hT)≃`, exhausting `corepTopos hT` by the filtered poset
`ClosedSmallRexSubcat (corepTopos hT)` of `u`-small full subcategories closed under finite colimits,
comparing each stage to a covariant representable on `(Cat_∞^{rex})ᵒᵖ` via
`areHomotopic_of_enrichedKanNatTrans`, and passing to the filtered colimit in `Fun((Cat_∞^{rex})ᵒᵖ, 𝒮)`
via `IsKappaFiltered.isPullbackSquare_comp_of_pointwise_colimitDiagram`.
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_fst whiskerLeft_snd
  whiskerRight_fst whiskerRight_snd)
open HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.EssentiallySmallInfinityCategories
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

universe u

namespace HigherToposTheory.RTopPullbacks

noncomputable section

private abbrev U3 := SSet.uliftFunctor.{u + 3, u + 2}

/-- The opposite of the widened simplicial category of small quasicategories with finite colimits
and right exact functors, matching the domain of `covPresheafEnrichedFunctor`. -/
abbrev rexOpSimplicial : SmallSimplicialCategory.{u + 2} :=
  NativeCoherentOpposite.O (coherentYonedaLift catInfinityRexSimplicial.{u})

local instance (priority := 2000) instEnrichedSSetSelf2 :
    EnrichedCategory SSet.{u + 2} SSet.{u + 2} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u + 2}

local instance (priority := 2000) instEnrichedSSetSelf1 :
    EnrichedCategory SSet.{u + 1} SSet.{u + 1} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u + 1}

/-! ### Section 1: Locally Kan properties and `rexCoreEnrichedFunctor` -/

theorem kanComplex_rexOpSimplicial_hom (X Y : rexOpSimplicial.{u}) :
    (X ⟶[SSet.{u + 2}] Y).KanComplex := by
  let A := Y.unop.down
  let B := X.unop.down
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  have : (U1.obj (rexFunctorCore A.1.1 B.1.1)).KanComplex :=
    (kanComplex_ulift_iff _).2 (kanComplex_rexFunctorCore A.1.1 B.1.1)
  have hAB : (A ⟶[SSet.{u + 1}] B).KanComplex :=
    kanComplex_of_iso (catInfinityRexHomIso A B).symm
  exact (kanComplex_ulift_iff _).2 hAB

private theorem range_le_equivalenceCore_of_kanComplex {K Q : SSet.{u + 1}}
    [K.KanComplex] [Q.Quasicategory] (f : K ⟶ Q) :
    Subcomplex.range f ≤ equivalenceCore Q := by
  intro n x hx
  rcases hx with ⟨y, rfl⟩
  intro e
  have hIsoK : IsIso (homMk (Edge.mk' (K.map e.op y))) :=
    isIso_homMk_of_kanComplex (K.map e.op y)
  have hMap : Q.map e.op (f.app n y) = ((Edge.mk' (K.map e.op y)).map f).edge :=
    (natTrans_naturality_app f e.op y).symm
  refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
  rw [hMap, isIso_homMk_mk'_iff']
  exact Functor.map_isIso (mapHomotopyCategory f) (homMk (Edge.mk' (K.map e.op y)))

private def homIncRex (A B : catInfinityRexSimplicial.{u}) :
    (A ⟶[SSet.{u + 1}] B) ⟶ (ihom (U1.obj A.1.1)).obj (U1.obj B.1.1) :=
  (vertexSpannedSubcomplex (catInfinity.vertexPredicate (fun _ _ g ↦ IsRightExact g)
    A.1 B.1)).ι ≫ catInfinity.homInclusion A.1 B.1

private theorem mono_rexCoreToFun (A : SSet.{u + 1}) (M : SSet.{u + 1}) :
    Mono ((equivalenceCore (rexFunctors A M : SSet.{u + 1})).ι ≫ (rexFunctors A M).ι) :=
  mono_comp _ _

private theorem ulift_μ_app {X Y : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) (y : Y.obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{w, v} X Y).app d
        ((ULift.up x, ULift.up y) : (SSet.uliftFunctor.{w, v}.obj X ⊗ SSet.uliftFunctor.{w, v}.obj Y).obj d) =
      ULift.up (x, y) := by
  apply ULift.ext; apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{w, v} X Y) d)
      ((ULift.up x, ULift.up y) : (SSet.uliftFunctor.{w, v}.obj X ⊗ SSet.uliftFunctor.{w, v}.obj Y).obj d))
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{w, v} X Y) d)
      ((ULift.up x, ULift.up y) : (SSet.uliftFunctor.{w, v}.obj X ⊗ SSet.uliftFunctor.{w, v}.obj Y).obj d))

private theorem sset_whiskerLeft_app {X Y Z : SSet.{v}} (f : Y ⟶ Z) (d : SimplexCategoryᵒᵖ)
    (p : (X ⊗ Y).obj d) :
    (X ◁ f).app d p = (p.1, f.app d p.2) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerLeft_fst X f) d) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerLeft_snd X f) d) p

private theorem sset_whiskerRight_app {X Y Z : SSet.{v}} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (p : (X ⊗ Z).obj d) :
    (f ▷ Z).app d p = (f.app d p.1, p.2) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerRight_fst f Z) d) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerRight_snd f Z) d) p

private theorem sset_braiding_app {X Y : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (p : (X ⊗ Y).obj d) :
    (β_ X Y).hom.app d p = (p.2, p.1) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by simp : (β_ X Y).hom ≫ fst Y X = snd X Y) d) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by simp : (β_ X Y).hom ≫ snd Y X = fst X Y) d) p

private theorem sset_associator_inv_app {X Y Z : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (p : (X ⊗ (Y ⊗ Z)).obj d) :
    (α_ X Y Z).inv.app d p = ((p.1, p.2.1), p.2.2) := by
  apply Prod.ext
  · apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (by simp : (α_ X Y Z).inv ≫ fst _ _ ≫ fst _ _ = fst _ _) d) p
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (by simp : (α_ X Y Z).inv ≫ fst _ _ ≫ snd _ _ = snd _ _ ≫ fst _ _) d) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by simp : (α_ X Y Z).inv ≫ snd _ _ = snd _ _ ≫ snd _ _) d) p

private theorem sset_associator_hom_app {X Y Z : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (p : ((X ⊗ Y) ⊗ Z).obj d) :
    (α_ X Y Z).hom.app d p = (p.1.1, (p.1.2, p.2)) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by simp : (α_ X Y Z).hom ≫ fst _ _ = fst _ _ ≫ fst _ _) d) p
  · apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (by simp : (α_ X Y Z).hom ≫ snd _ _ ≫ fst _ _ = fst _ _ ≫ snd _ _) d) p
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (by simp : (α_ X Y Z).hom ≫ snd _ _ ≫ snd _ _ = snd _ _) d) p

private theorem sset_rightUnitor_app {X : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (p : (X ⊗ 𝟙_ SSet.{v}).obj d) :
    (ρ_ X).hom.app d p = p.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (CartesianMonoidalCategory.rightUnitor_hom X) d) p

private theorem sset_tensorHom_app {X₁ Y₁ X₂ Y₂ : SSet.{v}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (d : SimplexCategoryᵒᵖ) (p : (X₁ ⊗ X₂).obj d) :
    (f ⊗ₘ g).app d p = (f.app d p.1, g.app d p.2) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by simp : (f ⊗ₘ g) ≫ fst _ _ = fst _ _ ≫ f) d) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (by simp : (f ⊗ₘ g) ≫ snd _ _ = snd _ _ ≫ g) d) p

private theorem isRightExact_ulift_iff {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) :
    IsRightExact (U1.map f) ↔ IsRightExact f := by
  change IsKappaRightExact (U1.map f) Cardinal.aleph0.{u + 1} ↔
    IsKappaRightExact f Cardinal.aleph0.{u}
  rw [← Cardinal.lift_aleph0.{u + 1, u},
    isKappaRightExact_lift_iff.{u + 1, u, u + 1} (U1.map f) Cardinal.aleph0.{u},
    isKappaRightExact_ulift_iff.{u, u + 1} f Cardinal.aleph0.{u}]

private theorem eHomEquiv_kanCat_eq {X Y : KanCat.{u + 2}} (f : X ⟶ Y) :
    eHomEquiv SSet.{u + 2} f = curry ((ρ_ X.obj).hom ≫ f.hom) := rfl

private theorem kanComplex_tensor' {A B : SSet.{u + 1}} [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  refine (kanComplex_iff_hornFilling (A ⊗ B)).2 fun n i σ₀ ↦ ?_
  obtain ⟨σ₁, h₁⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (σ₀ ≫ fst A B)
  obtain ⟨σ₂, h₂⟩ := (kanComplex_iff_hornFilling B).1 inferInstance n i (σ₀ ≫ snd A B)
  refine ⟨lift σ₁ σ₂, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]; exact h₁
  · rw [Category.assoc, lift_snd]; exact h₂

private theorem uncurry_yoneda_simplicialULiftExpComparison {X Y : SSet.{u}}
    (d : SimplexCategoryᵒᵖ) (a : ((ihom X).obj Y).obj d) :
    uncurry (SSet.yonedaEquiv.symm ((simplicialULiftExpComparison.{u, u + 1} X Y).app d (ULift.up a))) =
      (U1.obj X ◁ (uliftStdIso.{u, u + 1} d.unop).inv) ≫
        Functor.LaxMonoidal.μ U1 X (Δ[d.unop.len] : SSet.{u}) ≫
        U1.map (uncurry (SSet.yonedaEquiv.symm a)) := by
  have hYon : SSet.yonedaEquiv.symm ((simplicialULiftExpComparison.{u, u + 1} X Y).app d (ULift.up a)) =
      (uliftStdIso.{u, u + 1} d.unop).inv ≫ U1.map (SSet.yonedaEquiv.symm a) ≫
        simplicialULiftExpComparison.{u, u + 1} X Y := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hYon, uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
  change (U1.obj X ◁ (uliftStdIso.{u, u + 1} d.unop).inv) ≫
      ((U1.obj X ◁ U1.map (SSet.yonedaEquiv.symm a)) ≫
        Functor.LaxMonoidal.μ U1 X ((ihom X).obj Y)) ≫
      U1.map ((ihom.ev X).app Y) = _
  rw [Functor.LaxMonoidal.μ_natural_right, Category.assoc, ← U1.map_comp]
  rfl

private theorem uncurry_yoneda_simplicialULiftExpComparison2 {X Y : SSet.{u + 1}}
    (d : SimplexCategoryᵒᵖ) (a : ((ihom X).obj Y).obj d) :
    uncurry (SSet.yonedaEquiv.symm ((simplicialULiftExpComparison.{u + 1, u + 2} X Y).app d (ULift.up a))) =
      (U2.obj X ◁ (uliftStdIso.{u + 1, u + 2} d.unop).inv) ≫
        Functor.LaxMonoidal.μ U2 X (Δ[d.unop.len] : SSet.{u + 1}) ≫
        U2.map (uncurry (SSet.yonedaEquiv.symm a)) := by
  have hYon : SSet.yonedaEquiv.symm ((simplicialULiftExpComparison.{u + 1, u + 2} X Y).app d (ULift.up a)) =
      (uliftStdIso.{u + 1, u + 2} d.unop).inv ≫ U2.map (SSet.yonedaEquiv.symm a) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X Y := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hYon, uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
  change (U2.obj X ◁ (uliftStdIso.{u + 1, u + 2} d.unop).inv) ≫
      ((U2.obj X ◁ U2.map (SSet.yonedaEquiv.symm a)) ≫
        Functor.LaxMonoidal.μ U2 X ((ihom X).obj Y)) ≫
      U2.map ((ihom.ev X).app Y) = _
  rw [Functor.LaxMonoidal.μ_natural_right, Category.assoc, ← U2.map_comp]
  rfl

private theorem mono_simplicialULiftExpComparison' {X Y : SSet.{u}} :
    Mono (simplicialULiftExpComparison.{u, u + 1} X Y) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun ⟨a⟩ ⟨b⟩ hab ↦ ?_
  apply ULift.ext
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have h1 := congrArg (fun k ↦ uncurry (SSet.yonedaEquiv.symm k)) hab
  rw [uncurry_yoneda_simplicialULiftExpComparison, uncurry_yoneda_simplicialULiftExpComparison] at h1
  have h2 := (cancel_epi (U1.obj X ◁ (uliftStdIso.{u, u + 1} d.unop).inv)).1 h1
  have h3 := (cancel_epi (Functor.LaxMonoidal.μ U1 X (Δ[d.unop.len] : SSet.{u}))).1 h2
  exact fullyFaithfulSSetULift.{u, u + 1}.map_injective h3

private theorem mono_simplicialULiftExpComparison2 {X Y : SSet.{u + 1}} :
    Mono (simplicialULiftExpComparison.{u + 1, u + 2} X Y) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun ⟨a⟩ ⟨b⟩ hab ↦ ?_
  apply ULift.ext
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have h1 := congrArg (fun k ↦ uncurry (SSet.yonedaEquiv.symm k)) hab
  rw [uncurry_yoneda_simplicialULiftExpComparison2, uncurry_yoneda_simplicialULiftExpComparison2] at h1
  have h2 := (cancel_epi (U2.obj X ◁ (uliftStdIso.{u + 1, u + 2} d.unop).inv)).1 h1
  have h3 := (cancel_epi (Functor.LaxMonoidal.μ U2 X (Δ[d.unop.len] : SSet.{u + 1}))).1 h2
  exact fullyFaithfulSSetULift.{u + 1, u + 2}.map_injective h3

private theorem simplicialULiftExpComparison_vertex {X Y : SSet.{u}}
    (v : ((ihom X).obj Y) _⦋0⦌) :
    (simplicialULiftExpComparison.{u, u + 1} X Y).app (op ⦋0⦌) (ULift.up v) =
      SSet.functionSpaceVertexEquiv (U1.obj X) (U1.obj Y)
        (U1.map ((SSet.functionSpaceVertexEquiv X Y).symm v)) := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_yoneda_simplicialULiftExpComparison, uncurry_functionSpaceVertex]
  have hv : uncurry (SSet.yonedaEquiv.symm v) =
      fst X (Δ[0] : SSet.{u}) ≫ (SSet.functionSpaceVertexEquiv X Y).symm v := by
    rw [← uncurry_functionSpaceVertex]; congr 2; exact (Equiv.apply_symm_apply _ _).symm
  rw [hv, U1.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Category.assoc, Functor.Monoidal.μ_fst, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem monoidalClosed_comp_assoc (A B C D : SSet.{u + 1}) :
    (MonoidalClosed.comp A B C ▷ ((ihom C).obj D)) ≫ MonoidalClosed.comp A C D =
      (α_ ((ihom A).obj B) ((ihom B).obj C) ((ihom C).obj D)).hom ≫
        (((ihom A).obj B) ◁ MonoidalClosed.comp B C D) ≫ MonoidalClosed.comp A B D := by
  apply uncurry_injective
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, ⟨f, g⟩, h⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isRightExact_of_homIncRex {A B : catInfinityRexSimplicial.{u}}
    (v : (A ⟶[SSet.{u + 1}] B) _⦋0⦌) :
    IsRightExact ((SSet.functionSpaceVertexEquiv (U1.obj A.1.1) (U1.obj B.1.1)).symm
      ((homIncRex A B).app (op ⦋0⦌) v)) := by
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  let : (U1.obj A.1.1).Quasicategory := (quasicategory_ulift_iff _).2 A.1.2
  let : (U1.obj B.1.1).Quasicategory := (quasicategory_ulift_iff _).2 B.1.2
  have hCompEq : (catInfinityRexHomIso A B).hom ≫
      U1.map ((equivalenceCore (rexFunctors A.1.1 B.1.1 : SSet.{u})).ι ≫ (rexFunctors A.1.1 B.1.1).ι) ≫
      simplicialULiftExpComparison.{u, u + 1} A.1.1 B.1.1 = homIncRex A B := by
    have hInc : rexCoreInclusion A.1.1 B.1.1 ≫
        U1.map (equivalenceCore ((ihom A.1.1).obj B.1.1)).ι =
        U1.map ((equivalenceCore (rexFunctors A.1.1 B.1.1 : SSet.{u})).ι ≫
          (rexFunctors A.1.1 B.1.1).ι) := by
      dsimp only [rexCoreInclusion]
      rw [← U1.map_comp, equivalenceCoreMap_ι]
    dsimp only [homIncRex]
    rw [← catInfinityRexHomIso_hom_comp A B, ← Category.assoc (rexCoreInclusion A.1.1 B.1.1), hInc]
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hCompEq (op ⦋0⦌)) v
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at hApp
  generalize ((catInfinityRexHomIso A B).hom.app (op ⦋0⦌) v) = u at hApp
  rcases u with ⟨w⟩
  have hRex : IsRightExact ((SSet.functionSpaceVertexEquiv A.1.1 B.1.1).symm w.val.val) :=
    (mem_rexFunctors_zero w.val.val).1 w.val.property
  have hULift : IsRightExact (U1.map ((SSet.functionSpaceVertexEquiv A.1.1 B.1.1).symm w.val.val)) :=
    (isRightExact_ulift_iff _).2 hRex
  have hApp' : (homIncRex A B).app (op ⦋0⦌) v =
      (simplicialULiftExpComparison.{u, u + 1} A.1.1 B.1.1).app (op ⦋0⦌) (ULift.up w.val.val) :=
    hApp.symm
  have hEq : (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) (U1.obj B.1.1)).symm
      ((homIncRex A B).app (op ⦋0⦌) v) =
      U1.map ((SSet.functionSpaceVertexEquiv A.1.1 B.1.1).symm w.val.val) := by
    rw [hApp', simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply]
  rw [hEq]
  exact hULift

set_option backward.isDefEq.respectTransparency false in
/-- Strict precomposition `(A ⟶ B) ⊗ Core(Fun^{rex}(B↑, M)) ⟶ Core(Fun^{rex}(A↑, M))`. -/
private def rexPrecomp (A B : catInfinityRexSimplicial.{u}) (M : SSet.{u + 1}) [M.Quasicategory] :
    (A ⟶[SSet.{u + 1}] B) ⊗ rexFunctorCore (U1.obj B.1.1) M ⟶
      rexFunctorCore (U1.obj A.1.1) M := by
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  let : (U1.obj A.1.1).Quasicategory := (quasicategory_ulift_iff _).2 A.1.2
  let : (U1.obj B.1.1).Quasicategory := (quasicategory_ulift_iff _).2 B.1.2
  let : ((ihom (U1.obj A.1.1)).obj M).Quasicategory := quasicategory_ihom _ _
  let : (rexFunctors (U1.obj A.1.1) M : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (U1.obj (rexFunctorCore A.1.1 B.1.1)).KanComplex :=
    (kanComplex_ulift_iff _).2 (kanComplex_rexFunctorCore A.1.1 B.1.1)
  let : (A ⟶[SSet.{u + 1}] B).KanComplex :=
    kanComplex_of_iso (catInfinityRexHomIso A B).symm
  let : (rexFunctorCore (U1.obj B.1.1) M).KanComplex := kanComplex_rexFunctorCore _ M
  let : ((A ⟶[SSet.{u + 1}] B) ⊗ rexFunctorCore (U1.obj B.1.1) M).KanComplex :=
    kanComplex_tensor'
  let amb : (A ⟶[SSet.{u + 1}] B) ⊗ rexFunctorCore (U1.obj B.1.1) M ⟶
      (ihom (U1.obj A.1.1)).obj M :=
    (homIncRex A B ⊗ₘ ((equivalenceCore _).ι ≫ (rexFunctors _ _).ι)) ≫
      MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) M
  have hSubRex : Subcomplex.range amb ≤ rexFunctors (U1.obj A.1.1) M := by
    refine range_le_fullSubcategory_of_vertices _ _ fun ⟨v, w⟩ ↦ ?_
    let f := (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) (U1.obj B.1.1)).symm
      ((homIncRex A B).app (op ⦋0⦌) v)
    let g := (SSet.functionSpaceVertexEquiv (U1.obj B.1.1) M).symm w.val.val
    have hf : IsRightExact f := isRightExact_of_homIncRex v
    have hg : IsRightExact g := (mem_rexFunctors_zero w.val.val).1 w.val.property
    have hCompEq : (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) M).symm (amb.app (op ⦋0⦌) (v, w)) =
        f ≫ g := by
      apply (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) M).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [uncurry_functionSpaceVertex]
      have hf' : uncurry (SSet.yonedaEquiv.symm ((homIncRex A B).app (op ⦋0⦌) v)) =
          CartesianMonoidalCategory.fst _ _ ≫ f := by
        rw [← uncurry_functionSpaceVertex f]; congr 2; exact (Equiv.apply_symm_apply _ _).symm
      have hg' : uncurry (SSet.yonedaEquiv.symm w.val.val) =
          CartesianMonoidalCategory.fst _ _ ≫ g := by
        rw [← uncurry_functionSpaceVertex g]; congr 2; exact (Equiv.apply_symm_apply _ _).symm
      have hEval := congrArg (fun k : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (U1.obj A.1.1)).obj M ↦ uncurry k)
        (show SSet.yonedaEquiv.symm (amb.app (op ⦋0⦌) (v, w)) =
            lift (SSet.yonedaEquiv.symm ((homIncRex A B).app (op ⦋0⦌) v))
              (SSet.yonedaEquiv.symm w.val.val) ≫
            MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) M by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]; rfl)
      rw [hEval, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
        show (U1.obj A.1.1 ◁ lift (SSet.yonedaEquiv.symm ((homIncRex A B).app (op ⦋0⦌) v))
            (SSet.yonedaEquiv.symm w.val.val)) ≫
          (α_ (U1.obj A.1.1) ((ihom (U1.obj A.1.1)).obj (U1.obj B.1.1))
            ((ihom (U1.obj B.1.1)).obj M)).inv ≫
          ((ihom.ev (U1.obj A.1.1)).app (U1.obj B.1.1) ▷ ((ihom (U1.obj B.1.1)).obj M)) ≫
          (ihom.ev (U1.obj B.1.1)).app M =
          lift (lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm ((homIncRex A B).app (op ⦋0⦌) v)) ≫
              (ihom.ev (U1.obj A.1.1)).app (U1.obj B.1.1))
            (snd _ _ ≫ SSet.yonedaEquiv.symm w.val.val) ≫
          (ihom.ev (U1.obj B.1.1)).app M by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩; rfl]
      have h1 : lift (fst (U1.obj A.1.1) (Δ[0] : SSet.{u + 1}))
            (snd _ _ ≫ SSet.yonedaEquiv.symm ((homIncRex A B).app (op ⦋0⦌) v)) ≫
            (ihom.ev (U1.obj A.1.1)).app (U1.obj B.1.1) =
          fst (U1.obj A.1.1) (Δ[0] : SSet.{u + 1}) ≫ f := by
        rw [← hf']; rfl
      rw [h1]
      have h2 : lift (fst (U1.obj A.1.1) (Δ[0] : SSet.{u + 1}) ≫ f)
            (snd _ _ ≫ SSet.yonedaEquiv.symm w.val.val) ≫
            (ihom.ev (U1.obj B.1.1)).app M =
          (f ▷ (Δ[0] : SSet.{u + 1})) ≫ uncurry (SSet.yonedaEquiv.symm w.val.val) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩; rfl
      rw [h2, hg']
      simp
    change IsRightExact ((SSet.functionSpaceVertexEquiv (U1.obj A.1.1) M).symm (amb.app (op ⦋0⦌) (v, w)))
    rw [hCompEq]
    exact hf.comp hg
  let liftRex : (A ⟶[SSet.{u + 1}] B) ⊗ rexFunctorCore (U1.obj B.1.1) M ⟶
      (rexFunctors (U1.obj A.1.1) M : SSet.{u + 1}) :=
    Subcomplex.lift amb hSubRex
  exact Subcomplex.lift liftRex (range_le_equivalenceCore_of_kanComplex liftRex)

set_option backward.isDefEq.respectTransparency false in
private theorem rexPrecomp_ι (A B : catInfinityRexSimplicial.{u}) (M : SSet.{u + 1})
    [M.Quasicategory] :
    rexPrecomp A B M ≫ (equivalenceCore _).ι ≫ (rexFunctors _ _).ι =
      (homIncRex A B ⊗ₘ ((equivalenceCore _).ι ≫ (rexFunctors _ _).ι)) ≫
        MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) M := by
  dsimp only [rexPrecomp]
  rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem rexPrecomp_id (A : catInfinityRexSimplicial.{u}) (M : SSet.{u + 1})
    [M.Quasicategory] :
    (eId SSet.{u + 1} A ▷ rexFunctorCore (U1.obj A.1.1) M) ≫ rexPrecomp A A M =
      (λ_ (rexFunctorCore (U1.obj A.1.1) M)).hom := by
  have : Mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) M : SSet.{u + 1})).ι ≫
      (rexFunctors (U1.obj A.1.1) M).ι) := mono_rexCoreToFun _ _
  apply (cancel_mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) M : SSet.{u + 1})).ι ≫
    (rexFunctors (U1.obj A.1.1) M).ι)).1
  rw [Category.assoc, rexPrecomp_ι, ← Category.assoc, whiskerRight_comp_tensorHom]
  have hIdA : eId SSet.{u + 1} A ≫ homIncRex A A = MonoidalClosed.id (U1.obj A.1.1) := by
    dsimp only [homIncRex]
    rw [← Category.assoc]
    have hSub : eId SSet.{u + 1} A ≫ (vertexSpannedSubcomplex _).ι = eId SSet.{u + 1} A.1 := rfl
    rw [hSub, catInfinity.eId_homInclusion]
  rw [hIdA, tensorHom_def', Category.assoc]
  have hIdComp : (MonoidalClosed.id (U1.obj A.1.1) ▷ ((ihom (U1.obj A.1.1)).obj M)) ≫
      MonoidalClosed.comp (U1.obj A.1.1) (U1.obj A.1.1) M = (λ_ _).hom := by
    rw [← cancel_epi (λ_ ((ihom (U1.obj A.1.1)).obj M)).inv, ← Category.assoc]
    exact (MonoidalClosed.id_comp (U1.obj A.1.1) M).trans (Iso.inv_hom_id _).symm
  rw [hIdComp]
  exact leftUnitor_naturality _

set_option backward.isDefEq.respectTransparency false in
private theorem rexPrecomp_comp (A B C : catInfinityRexSimplicial.{u}) (M : SSet.{u + 1})
    [M.Quasicategory] :
    (eComp SSet.{u + 1} A B C ▷ rexFunctorCore (U1.obj C.1.1) M) ≫ rexPrecomp A C M =
      (α_ (A ⟶[SSet.{u + 1}] B) (B ⟶[SSet.{u + 1}] C) (rexFunctorCore (U1.obj C.1.1) M)).hom ≫
        ((A ⟶[SSet.{u + 1}] B) ◁ rexPrecomp B C M) ≫ rexPrecomp A B M := by
  have : Mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) M : SSet.{u + 1})).ι ≫
      (rexFunctors (U1.obj A.1.1) M).ι) := mono_rexCoreToFun _ _
  apply (cancel_mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) M : SSet.{u + 1})).ι ≫
    (rexFunctors (U1.obj A.1.1) M).ι)).1
  have hCompSub : eComp SSet.{u + 1} A B C ≫ homIncRex A C =
      (homIncRex A B ⊗ₘ homIncRex B C) ≫
        MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) (U1.obj C.1.1) := by
    dsimp only [homIncRex]
    rw [← Category.assoc]
    have h1 : eComp SSet.{u + 1} A B C ≫ (vertexSpannedSubcomplex _).ι =
        ((vertexSpannedSubcomplex _).ι ⊗ₘ (vertexSpannedSubcomplex _).ι) ≫
          eComp SSet.{u + 1} A.1 B.1 C.1 := rfl
    rw [h1, Category.assoc, catInfinity.eComp_homInclusion, ← Category.assoc,
      tensorHom_comp_tensorHom]
  rw [Category.assoc, rexPrecomp_ι, Category.assoc, Category.assoc, rexPrecomp_ι]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨g, f⟩, h⟩
  have hAssoc := ConcreteCategory.congr_hom (NatTrans.congr_app
    (monoidalClosed_comp_assoc (U1.obj A.1.1) (U1.obj B.1.1) (U1.obj C.1.1) M) d)
    ((((homIncRex A B).app d g, (homIncRex B C).app d f), h.val.val) :
      ((((ihom (U1.obj A.1.1)).obj (U1.obj B.1.1) ⊗ (ihom (U1.obj B.1.1)).obj (U1.obj C.1.1)) ⊗
        (ihom (U1.obj C.1.1)).obj M)).obj d)
  have hCompRex := ConcreteCategory.congr_hom (NatTrans.congr_app hCompSub d)
    ((g, f) : ((A ⟶[SSet.{u + 1}] B) ⊗ (B ⟶[SSet.{u + 1}] C)).obj d)
  have hR1 := ConcreteCategory.congr_hom (NatTrans.congr_app (rexPrecomp_ι B C M) d)
    ((f, h) : ((B ⟶[SSet.{u + 1}] C) ⊗ rexFunctorCore (U1.obj C.1.1) M).obj d)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hAssoc hCompRex hR1
  change (MonoidalClosed.comp (U1.obj A.1.1) (U1.obj C.1.1) M).app d
      ((homIncRex A C).app d ((eComp SSet.{u + 1} A B C).app d (g, f)), h.val.val) =
    (MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) M).app d
      ((homIncRex A B).app d g,
        (rexFunctors (U1.obj B.1.1) M).ι.app d
          ((equivalenceCore _).ι.app d ((rexPrecomp B C M).app d (f, h))))
  rw [hCompRex, hR1]
  exact hAssoc

private theorem uncurry_tensorHom_comp {X Y Z P Q : SSet.{u + 2}}
    (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    uncurry ((curry f ⊗ₘ curry g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X P Q).inv ≫ (f ▷ Q) ≫ g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, p, q⟩
  change ((ihom.ev Y).app Z).app d
      (((ihom.ev X).app Y).app d (x, (curry f).app d p), (curry g).app d q) =
    g.app d (f.app d (x, p), q)
  have hf : ((ihom.ev X).app Y).app d (x, (curry f).app d p) = f.app d (x, p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (uncurry_curry f) d) ((x, p) : (X ⊗ P).obj d)
  have hg : ((ihom.ev Y).app Z).app d (f.app d (x, p), (curry g).app d q) =
      g.app d (f.app d (x, p), q) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (uncurry_curry g) d)
      ((f.app d (x, p), q) : (Y ⊗ Q).obj d)
  rw [hf, hg]

private theorem uncurry_kanNatTrans_eq {P Q R S T : SSet.{v}}
    (L : P ⊗ Q ⟶ R) (M : R ⟶ T) (N : P ⟶ S) (K : S ⊗ Q ⟶ T)
    (h : L ≫ M = (N ▷ Q) ≫ K) :
    (α_ P Q (𝟙_ SSet.{v})).inv ≫ (L ▷ 𝟙_ SSet.{v}) ≫ (ρ_ R).hom ≫ M =
      (P ◁ (β_ Q (𝟙_ SSet.{v})).hom) ≫ (α_ P (𝟙_ SSet.{v}) Q).inv ≫
        (((ρ_ P).hom ≫ N) ▷ Q) ≫ K := by
  have hL : (α_ P Q (𝟙_ SSet.{v})).inv ≫ (L ▷ 𝟙_ SSet.{v}) ≫ (ρ_ R).hom =
      (P ◁ (ρ_ Q).hom) ≫ L := by
    rw [rightUnitor_naturality L, ← Category.assoc]
    congr 1
  have hR : (P ◁ (β_ Q (𝟙_ SSet.{v})).hom) ≫ (α_ P (𝟙_ SSet.{v}) Q).inv ≫
      (((ρ_ P).hom ≫ N) ▷ Q) = (P ◁ (ρ_ Q).hom) ≫ (N ▷ Q) := by
    rw [comp_whiskerRight, ← Category.assoc (α_ P (𝟙_ SSet.{v}) Q).inv,
      ← Category.assoc (P ◁ (β_ Q (𝟙_ SSet.{v})).hom)]
    congr 1
  calc (α_ P Q (𝟙_ SSet.{v})).inv ≫ (L ▷ 𝟙_ SSet.{v}) ≫ (ρ_ R).hom ≫ M
      = ((α_ P Q (𝟙_ SSet.{v})).inv ≫ (L ▷ 𝟙_ SSet.{v}) ≫ (ρ_ R).hom) ≫ M := by
          simp only [Category.assoc]
    _ = (P ◁ (ρ_ Q).hom) ≫ L ≫ M := by rw [hL, Category.assoc]
    _ = (P ◁ (ρ_ Q).hom) ≫ (N ▷ Q) ≫ K := by rw [h]
    _ = ((P ◁ (β_ Q (𝟙_ SSet.{v})).hom) ≫ (α_ P (𝟙_ SSet.{v}) Q).inv ≫
          (((ρ_ P).hom ≫ N) ▷ Q)) ≫ K := by rw [← Category.assoc, ← hR]
    _ = _ := by simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Covariant enriched functor `(Cat_∞^{rex})ᵒᵖ↑ ⟶ KanCat.{u + 2}` sending `A` to
`U2(Core(Fun^{rex}(A↑, M)))` with action by precomposition. -/
def rexCoreEnrichedFunctor (M : SSet.{u + 1}) [M.Quasicategory] :
    EnrichedFunctor SSet.{u + 2} rexOpSimplicial.{u} KanCat.{u + 2} where
  obj X :=
    ⟨U2.obj (rexFunctorCore (U1.obj X.unop.down.1.1) M),
      (kanComplex_ulift_iff _).2 (kanComplex_rexFunctorCore _ M)⟩
  map X Y :=
    let A := Y.unop.down
    let B := X.unop.down
    curry ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) M)) (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
      Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B M))
  map_id X := by
    let A := X.unop.down
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hR : uncurry (eId SSet.{u + 2} (⟨U2.obj (rexFunctorCore (U1.obj A.1.1) M),
        (kanComplex_ulift_iff _).2 (kanComplex_rexFunctorCore _ M)⟩ : KanCat.{u + 2})) =
        (ρ_ _).hom := by
      change uncurry (curry (ρ_ _).hom) = _; exact uncurry_curry _
    rw [hR]
    change (U2.obj (rexFunctorCore (U1.obj A.1.1) M) ◁ (Functor.LaxMonoidal.ε U2 ≫ U2.map (eId SSet.{u + 1} A))) ≫
        (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A A M) = (ρ_ _).hom
    rw [whiskerLeft_comp, Category.assoc,
      ← Category.assoc (U2.obj _ ◁ U2.map _), braiding_naturality_right, Category.assoc,
      ← Category.assoc (_ ▷ _), Functor.LaxMonoidal.μ_natural_left, Category.assoc,
      ← U2.map_comp, rexPrecomp_id]
    have hSnd : (λ_ (rexFunctorCore (U1.obj A.1.1) M)).hom =
        snd (𝟙_ SSet.{u + 1}) (rexFunctorCore (U1.obj A.1.1) M) :=
      CartesianMonoidalCategory.leftUnitor_hom _
    have hFst : (ρ_ (U2.obj (rexFunctorCore (U1.obj A.1.1) M))).hom =
        fst (U2.obj (rexFunctorCore (U1.obj A.1.1) M)) (𝟙_ SSet.{u + 2}) :=
      CartesianMonoidalCategory.rightUnitor_hom _
    rw [hSnd, Functor.Monoidal.μ_snd, hFst]
    have hBSnd : (β_ (U2.obj (rexFunctorCore (U1.obj A.1.1) M)) (U2.obj (𝟙_ SSet.{u + 1}))).hom ≫
        snd (U2.obj (𝟙_ SSet.{u + 1})) (U2.obj (rexFunctorCore (U1.obj A.1.1) M)) =
        fst (U2.obj (rexFunctorCore (U1.obj A.1.1) M)) (U2.obj (𝟙_ SSet.{u + 1})) := by simp
    rw [hBSnd, whiskerLeft_fst]
  map_comp X Y Z := by
    let C := X.unop.down
    let B := Y.unop.down
    let A := Z.unop.down
    let fBC := (β_ (U2.obj (rexFunctorCore (U1.obj C.1.1) M)) (U2.obj (B ⟶[SSet.{u + 1}] C))).hom ≫
      Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp B C M)
    let fAB := (β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) M)) (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
      Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B M)
    let fAC := (β_ (U2.obj (rexFunctorCore (U1.obj C.1.1) M)) (U2.obj (A ⟶[SSet.{u + 1}] C))).hom ≫
      Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A C M)
    apply uncurry_injective
    change uncurry (eComp SSet.{u + 2} X Y Z ≫ curry fAC) =
      uncurry ((curry fBC ⊗ₘ curry fAB) ≫ MonoidalClosed.comp _ _ _)
    rw [uncurry_natural_left, uncurry_curry, uncurry_tensorHom_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨h⟩, ⟨f⟩, ⟨g⟩⟩
    dsimp only [fBC, fAB, fAC]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_whiskerLeft_app]
    change (U2.map (rexPrecomp A C M)).app d
        ((Functor.LaxMonoidal.μ U2 _ _).app d
          ((eComp SSet.{u + 2} X Y Z).app d (ULift.up f, ULift.up g), ULift.up h)) =
      (U2.map (rexPrecomp A B M)).app d
        ((Functor.LaxMonoidal.μ U2 _ _).app d
          (ULift.up g,
           (U2.map (rexPrecomp B C M)).app d
             ((Functor.LaxMonoidal.μ U2 _ _).app d (ULift.up f, ULift.up h))))
    have heCompApp : (eComp SSet.{u + 2} X Y Z).app d (ULift.up f, ULift.up g) =
        ULift.up ((eComp SSet.{u + 1} A B C).app d (g, f)) := by
      change (U2.map (eComp SSet.{u + 1} A B C)).app d
          ((Functor.LaxMonoidal.μ U2 _ _).app d
            ((β_ (U2.obj (B ⟶[SSet.{u + 1}] C)) (U2.obj (A ⟶[SSet.{u + 1}] B))).hom.app d
              (ULift.up f, ULift.up g))) = _
      rw [sset_braiding_app, ulift_μ_app]
      rfl
    rw [heCompApp, ulift_μ_app, ulift_μ_app]
    change (U2.map (rexPrecomp A C M)).app d
        (ULift.up ((eComp SSet.{u + 1} A B C).app d (g, f), h)) =
      (U2.map (rexPrecomp A B M)).app d
        ((Functor.LaxMonoidal.μ U2 _ _).app d
          (ULift.up g, ULift.up ((rexPrecomp B C M).app d (f, h))))
    rw [ulift_μ_app]
    have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app (rexPrecomp_comp A B C M) d)
      (((g, f), h) :
        (((A ⟶[SSet.{u + 1}] B) ⊗ (B ⟶[SSet.{u + 1}] C)) ⊗
          rexFunctorCore (U1.obj C.1.1) M).obj d)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_whiskerRight_app,
      sset_associator_hom_app] at hComp
    exact congrArg ULift.up hComp

/-! ### Section 2: Comparison 1 (`covPresheafEnrichedFunctor ⋙ Hom(T, -)` ≃ `rexCoreEnrichedFunctor (corepTopos hT)`) -/

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem areHomotopic_covPresheaf_representable {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) :
    let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    AreHomotopic
      (liftedSimplicialNerveMap
        (covPresheafEnrichedFunctor.{u}.comp SSet.{u + 2}
          (covariantHomLabel kanComplex_rTopSimplicial_hom (RTopStrict.of hT))))
      (liftedSimplicialNerveMap (rexCoreEnrichedFunctor (corepTopos hT : SSet.{u + 1}))) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let F := covPresheafEnrichedFunctor.{u}.comp SSet.{u + 2}
    (covariantHomLabel kanComplex_rTopSimplicial_hom (RTopStrict.of hT))
  let G := rexCoreEnrichedFunctor (corepTopos hT : SSet.{u + 1})
  let α : ∀ X : rexOpSimplicial.{u}, F.obj X ⟶ G.obj X := fun X ↦
    letI : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    ObjectProperty.homMk (rTopCovPresheafHomIso hT X.unop.down).hom
  have hα : ∀ X : rexOpSimplicial.{u}, simplicialGeometricWeakEquivalences (α X).hom := fun X ↦ by
    let : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    exact MorphismProperty.of_isIso _ (rTopCovPresheafHomIso hT X.unop.down).hom
  have hnat : KanNatTransCond F G α := by
    intro X Y
    let B := X.unop.down
    let A := Y.unop.down
    let : A.1.1.Quasicategory := A.1.2
    let : B.1.1.Quasicategory := B.1.2
    let PA := RTopStrict.of (isInfinityTopos_covPresheaves A.1.1)
    let PB := RTopStrict.of (isInfinityTopos_covPresheaves B.1.1)
    let PT := RTopStrict.of hT
    let embA : U2.obj (rexFunctorCore (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})) ⟶
        U2.obj ((ihom (U1.obj A.1.1)).obj ((ihom T).obj spaces.{u})) :=
      U2.map (equivalenceCoreMap ((rexFunctors _ _).ι ≫
          (ihom (U1.obj A.1.1)).map (corepTopos hT).ι) ≫
        (equivalenceCore ((ihom (U1.obj A.1.1)).obj ((ihom T).obj spaces.{u}))).ι)
    have hMonoEmbA : Mono embA := by
      have : Mono ((rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})).ι ≫
          (ihom (U1.obj A.1.1)).map (corepTopos hT).ι) := mono_comp _ _
      have h1 : Mono (equivalenceCoreMap ((rexFunctors (U1.obj A.1.1)
          (corepTopos hT : SSet.{u + 1})).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)) := by
        have h := equivalenceCoreMap_ι ((rexFunctors (U1.obj A.1.1)
          (corepTopos hT : SSet.{u + 1})).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)
        have hm : Mono ((equivalenceCore _).ι ≫ ((rexFunctors _ _).ι ≫
            (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)) := mono_comp _ _
        rw [← h] at hm; exact mono_of_mono _ (equivalenceCore _).ι
      exact U2.map_mono _
    have hCompCore : ∀ (Z : catInfinityRexSimplicial.{u}),
        letI : Z.1.1.Quasicategory := Z.1.2
        (rTopCovPresheafHomIso hT Z).hom ≫
          U2.map (equivalenceCoreMap ((rexFunctors _ _).ι ≫
            (ihom (U1.obj Z.1.1)).map (corepTopos hT).ι) ≫ (equivalenceCore _).ι) =
          (rTopHomIso PT (RTopStrict.of (isInfinityTopos_covPresheaves Z.1.1))).hom ≫
            U2.map ((equivalenceCore _).ι ≫
              (ClosedComplementSubtopos.geometricMorphisms T (covPresheaves Z.1.1)).ι ≫
              (expSwap T Z.1.1).hom) := fun Z ↦ by
      let : Z.1.1.Quasicategory := Z.1.2
      rw [U2.map_comp, ← Category.assoc, rTopCovPresheafHomIso_hom_comp hT Z, Category.assoc,
        ← U2.map_comp, equivalenceCoreMap_ι]
    have hNatRex : rexPrecomp A B (corepTopos hT : SSet.{u + 1}) ≫
        equivalenceCoreMap ((rexFunctors _ _).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι) ≫
        (equivalenceCore _).ι =
        (homIncRex A B ⊗ₘ ((equivalenceCore _).ι ≫ (rexFunctors _ _).ι ≫
          (ihom (U1.obj B.1.1)).map (corepTopos hT).ι)) ≫
        MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) ((ihom T).obj spaces.{u}) := by
      rw [equivalenceCoreMap_ι]
      have hA1 : rexPrecomp A B (corepTopos hT : SSet.{u + 1}) ≫
          (equivalenceCore _).ι ≫ (rexFunctors _ _).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι =
          (rexPrecomp A B (corepTopos hT : SSet.{u + 1}) ≫ (equivalenceCore _).ι ≫ (rexFunctors _ _).ι) ≫
            (ihom (U1.obj A.1.1)).map (corepTopos hT).ι := by
        simp only [Category.assoc]
      rw [hA1, rexPrecomp_ι, Category.assoc]
      have hCompNat : MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) (corepTopos hT : SSet.{u + 1}) ≫
          (ihom (U1.obj A.1.1)).map (corepTopos hT).ι =
          (𝟙 _ ⊗ₘ (ihom (U1.obj B.1.1)).map (corepTopos hT).ι) ≫
            MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) ((ihom T).obj spaces.{u}) := by
        apply uncurry_injective
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, p, q⟩; rfl
      rw [hCompNat, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
    have hLift : eComp SSet.{u + 2} PT PB PA ≫ (rTopHomIso PT PA).hom ≫ coreLift PT.val PA.val =
        (((rTopHomIso PT PB).hom ≫ coreLift PT.val PB.val) ⊗ₘ
          ((rTopHomIso PB PA).hom ≫ coreLift PB.val PA.val)) ≫
        MonoidalClosed.comp (U2.obj T) (U2.obj (covPresheaves B.1.1)) (U2.obj (covPresheaves A.1.1)) := by
      have h1 : (rTopHomIso PT PA).hom ≫ coreLift PT.val PA.val = homLift PT.val PA.val :=
        (exists_homIso PT.val PA.val).choose_spec
      have h2 : (rTopHomIso PT PB).hom ≫ coreLift PT.val PB.val = homLift PT.val PB.val :=
        (exists_homIso PT.val PB.val).choose_spec
      have h3 : (rTopHomIso PB PA).hom ≫ coreLift PB.val PA.val = homLift PB.val PA.val :=
        (exists_homIso PB.val PA.val).choose_spec
      rw [h1, h2, h3]
      unfold homLift
      change (eComp SSet.{u + 2} PT PB PA ≫ rTopSubcategory.{u}.inclusion.map PT PA) ≫
        catInfinity.homInclusion PT.val PA.val = _
      rw [rTopSubcategory.{u}.inclusion.map_comp PT PB PA, Category.assoc]
      change (rTopSubcategory.{u}.inclusion.map PT PB ⊗ₘ rTopSubcategory.{u}.inclusion.map PB PA) ≫
        eComp SSet.{u + 2} PT.val PB.val PA.val ≫ catInfinity.homInclusion PT.val PA.val = _
      rw [catInfinity.eComp_homInclusion, ← Category.assoc, tensorHom_comp_tensorHom]
      rfl
    have hCovEq : covPresheafEnrichedFunctor.map X Y ≫ (rTopHomIso PB PA).hom ≫ coreLift PB.val PA.val =
        U2.map (homIncRex A B ≫ covPresheafRestrictionInternal A.1.1 B.1.1) ≫
          simplicialULiftExpComparison (covPresheaves B.1.1) (covPresheaves A.1.1) := by
      dsimp only [covPresheafEnrichedFunctor, homIncRex]
      rw [Category.assoc, Iso.inv_hom_id_assoc, covPresheafMapToCore_coreLift]
      simp only [Category.assoc]; rfl
    apply uncurry_injective
    apply (cancel_mono embA).1
    have hFmap : F.map X Y =
        curry ((((PT ⟶[SSet.{u + 2}] PB) ◁ covPresheafEnrichedFunctor.map X Y)) ≫
          eComp SSet.{u + 2} PT PB PA) := by
      change covPresheafEnrichedFunctor.map X Y ≫ curry (eComp SSet.{u + 2} PT PB PA) = _
      rw [← curry_natural_left]
    have hUncL : uncurry ((F.map X Y ⊗ₘ eHomEquiv SSet.{u + 2} (α Y)) ≫
        eComp SSet.{u + 2} (F.obj X) (F.obj Y) (G.obj Y)) =
        (α_ (PT ⟶[SSet.{u + 2}] PB) (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).inv ≫
        (((PT ⟶[SSet.{u + 2}] PB) ◁ covPresheafEnrichedFunctor.map X Y ≫
          eComp SSet.{u + 2} PT PB PA) ▷ 𝟙_ SSet.{u + 2}) ≫
        (ρ_ _).hom ≫ (rTopCovPresheafHomIso hT A).hom := by
      rw [hFmap, eHomEquiv_kanCat_eq]
      exact uncurry_tensorHom_comp
        (((PT ⟶[SSet.{u + 2}] PB) ◁ covPresheafEnrichedFunctor.map X Y) ≫
          eComp SSet.{u + 2} PT PB PA)
        ((ρ_ _).hom ≫ (rTopCovPresheafHomIso hT A).hom)
    have hUncR : uncurry ((β_ (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).hom ≫
        (eHomEquiv SSet.{u + 2} (α X) ⊗ₘ G.map X Y) ≫
        eComp SSet.{u + 2} (F.obj X) (G.obj X) (G.obj Y)) =
        ((PT ⟶[SSet.{u + 2}] PB) ◁ (β_ (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).hom) ≫
        (α_ (PT ⟶[SSet.{u + 2}] PB) (𝟙_ SSet.{u + 2}) (X ⟶[SSet.{u + 2}] Y)).inv ≫
        (((ρ_ _).hom ≫ (rTopCovPresheafHomIso hT B).hom) ▷ (X ⟶[SSet.{u + 2}] Y)) ≫
        (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫
        U2.map (rexPrecomp A B (corepTopos hT : SSet.{u + 1})) := by
      rw [uncurry_natural_left]
      congr 1
      dsimp only [G, rexCoreEnrichedFunctor]
      rw [eHomEquiv_kanCat_eq]
      exact uncurry_tensorHom_comp
        ((ρ_ _).hom ≫ (rTopCovPresheafHomIso hT B).hom)
        ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) (corepTopos hT : SSet.{u + 1})))
            (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
          Functor.LaxMonoidal.μ U2 _ _ ≫
          U2.map (rexPrecomp A B (corepTopos hT : SSet.{u + 1})))
    change uncurry ((F.map X Y ⊗ₘ eHomEquiv SSet.{u + 2} (α Y)) ≫
        eComp SSet.{u + 2} (F.obj X) (F.obj Y) (G.obj Y)) ≫ embA =
      uncurry ((β_ (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).hom ≫
        (eHomEquiv SSet.{u + 2} (α X) ⊗ₘ G.map X Y) ≫
        eComp SSet.{u + 2} (F.obj X) (G.obj X) (G.obj Y)) ≫ embA
    rw [hUncL, hUncR]
    simp only [Category.assoc]
    refine uncurry_kanNatTrans_eq
      (((PT ⟶[SSet.{u + 2}] PB) ◁ covPresheafEnrichedFunctor.map X Y) ≫
        eComp SSet.{u + 2} PT PB PA)
      ((rTopCovPresheafHomIso hT A).hom ≫ embA)
      (rTopCovPresheafHomIso hT B).hom
      ((β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫
        U2.map (rexPrecomp A B (corepTopos hT : SSet.{u + 1})) ≫ embA) ?_
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨u, f⟩
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_whiskerLeft_app,
      sset_whiskerRight_app, sset_braiding_app]
    rcases f with ⟨f⟩
    apply ULift.ext
    have hL1 : (embA.app d ((rTopCovPresheafHomIso hT A).hom.app d
        ((eComp SSet.{u + 2} PT PB PA).app d
          (u, (covPresheafEnrichedFunctor.map X Y).app d
            (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d))))).down =
        ((expSwap T A.1.1).hom.app d
          (((equivalenceCore _).ι ≫
            (ClosedComplementSubtopos.geometricMorphisms T (covPresheaves A.1.1)).ι).app d
            (((rTopHomIso PT PA).hom.app d
              ((eComp SSet.{u + 2} PT PB PA).app d
                (u, (covPresheafEnrichedFunctor.map X Y).app d
                  (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)))).down))) :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hCompCore A) d) _)
    have hRTopComp : ((rTopHomIso PT PA).hom.app d
        ((eComp SSet.{u + 2} PT PB PA).app d
          (u, (covPresheafEnrichedFunctor.map X Y).app d
            (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)))).down.val.val =
        (MonoidalClosed.comp T (covPresheaves B.1.1) (covPresheaves A.1.1)).app d
          (((rTopHomIso PT PB).hom.app d u).down.val.val,
           (covPresheafRestrictionInternal A.1.1 B.1.1).app d ((homIncRex A B).app d f)) := by
      have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hLift d)
        ((u, (covPresheafEnrichedFunctor.map X Y).app d
          (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)) :
          ((PT ⟶[SSet.{u + 2}] PB) ⊗ (PB ⟶[SSet.{u + 2}] PA)).obj d)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app] at hApp
      have hSecond := ConcreteCategory.congr_hom (NatTrans.congr_app hCovEq d)
        (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hSecond
      have hCoreLift : ∀ (W : SSet.{u + 1}) (hW : IsInfinityTopos.{u, u + 1} W)
          (z : (U2.obj (equivalenceCore
            (ClosedComplementSubtopos.geometricMorphisms T W : SSet.{u + 1}))).obj d),
          (coreLift PT.val (RTopStrict.of hW).val).app d z =
            (simplicialULiftExpComparison T W).app d (ULift.up z.down.val.val) :=
        fun _ _ ⟨_⟩ ↦ rfl
      have hRes : (simplicialULiftExpComparison T (covPresheaves A.1.1)).app d
          (ULift.up (((rTopHomIso PT PA).hom.app d
            ((eComp SSet.{u + 2} PT PB PA).app d
              (u, (covPresheafEnrichedFunctor.map X Y).app d
                (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)))).down.val.val)) =
          (simplicialULiftExpComparison T (covPresheaves A.1.1)).app d
            (ULift.up ((MonoidalClosed.comp T (covPresheaves B.1.1) (covPresheaves A.1.1)).app d
              (((rTopHomIso PT PB).hom.app d u).down.val.val,
               (covPresheafRestrictionInternal A.1.1 B.1.1).app d ((homIncRex A B).app d f)))) := by
        have hCompU := ConcreteCategory.congr_hom (NatTrans.congr_app
          (uliftExpComparison_comp T (covPresheaves B.1.1) (covPresheaves A.1.1)) d)
          ((ULift.up (((rTopHomIso PT PB).hom.app d u).down.val.val),
            ULift.up ((covPresheafRestrictionInternal A.1.1 B.1.1).app d ((homIncRex A B).app d f))) :
            (U2.obj ((ihom T).obj (covPresheaves B.1.1)) ⊗
              U2.obj ((ihom (covPresheaves B.1.1)).obj (covPresheaves A.1.1))).obj d)
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app] at hCompU
        rw [ulift_μ_app] at hCompU
        rw [← hCoreLift (covPresheaves A.1.1) (isInfinityTopos_covPresheaves A.1.1),
          hApp, hCoreLift (covPresheaves B.1.1) (isInfinityTopos_covPresheaves B.1.1)]
        exact (congrArg (fun k ↦ (MonoidalClosed.comp (U2.obj T) (U2.obj (covPresheaves B.1.1))
          (U2.obj (covPresheaves A.1.1))).app d
          ((simplicialULiftExpComparison T (covPresheaves B.1.1)).app d
            (ULift.up (((rTopHomIso PT PB).hom.app d u).down.val.val)), k)) hSecond).trans
          hCompU.symm
      have : Mono (simplicialULiftExpComparison.{u + 1, u + 2} T (covPresheaves A.1.1)) :=
        mono_simplicialULiftExpComparison2
      have hInj : Function.Injective ((simplicialULiftExpComparison T (covPresheaves A.1.1)).app d) :=
        (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance d)
      exact congrArg ULift.down (hInj hRes)
    have hSwap := ConcreteCategory.congr_hom (NatTrans.congr_app (expSwap_natural_comp T A.1.1 B.1.1) d)
      ((((rTopHomIso PT PB).hom.app d u).down.val.val, (homIncRex A B).app d f) :
        (((ihom T).obj (covPresheaves B.1.1)) ⊗ ((ihom (U1.obj A.1.1)).obj (U1.obj B.1.1))).obj d)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app,
      sset_braiding_app, NatTrans.id_app, ConcreteCategory.id_apply] at hSwap
    have hB := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hCompCore B) d) u)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hB
    have hR1 := ConcreteCategory.congr_hom (NatTrans.congr_app hNatRex d)
      ((f, ((rTopCovPresheafHomIso hT B).hom.app d u).down) :
        ((A ⟶[SSet.{u + 1}] B) ⊗ rexFunctorCore (U1.obj B.1.1) (corepTopos hT : SSet.{u + 1})).obj d)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app] at hR1
    have hMuR : (Functor.LaxMonoidal.μ U2 _ _).app d
        (ULift.up f, (rTopCovPresheafHomIso hT B).hom.app d u) =
        ULift.up (f, ((rTopCovPresheafHomIso hT B).hom.app d u).down) := by
      generalize (rTopCovPresheafHomIso hT B).hom.app d u = z
      rcases z with ⟨z'⟩
      exact ulift_μ_app d f z'
    refine hL1.trans (Eq.trans ?_ (congrArg (fun z ↦
      (embA.app d ((U2.map (rexPrecomp A B (corepTopos hT : SSet.{u + 1}))).app d z)).down)
        hMuR.symm))
    have hRhs : (embA.app d ((U2.map (rexPrecomp A B (corepTopos hT : SSet.{u + 1}))).app d
        (ULift.up (f, ((rTopCovPresheafHomIso hT B).hom.app d u).down)))).down =
        ((equivalenceCore ((ihom (U1.obj A.1.1)).obj ((ihom T).obj spaces.{u}))).ι.app d)
          ((equivalenceCoreMap _).app d
            ((rexPrecomp A B (corepTopos hT : SSet.{u + 1})).app d
              (f, ((rTopCovPresheafHomIso hT B).hom.app d u).down))) := rfl
    have hCoreVal : ((equivalenceCore _).ι ≫
        (ClosedComplementSubtopos.geometricMorphisms T (covPresheaves A.1.1)).ι).app d
        (((rTopHomIso PT PA).hom.app d
          ((eComp SSet.{u + 2} PT PB PA).app d
            (u, (covPresheafEnrichedFunctor.map X Y).app d
              (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)))).down) =
        (((rTopHomIso PT PA).hom.app d
          ((eComp SSet.{u + 2} PT PB PA).app d
            (u, (covPresheafEnrichedFunctor.map X Y).app d
              (ULift.up f : (X ⟶[SSet.{u + 2}] Y).obj d)))).down).val.val := rfl
    rw [hRhs, hR1, hCoreVal, hRTopComp]
    have hB' : ((ihom (U1.obj B.1.1)).map (corepTopos hT).ι).app d
        (((rexFunctors (U1.obj B.1.1) (corepTopos hT : SSet.{u + 1})).ι.app d)
          (((equivalenceCore _).ι.app d) (((rTopCovPresheafHomIso hT B).hom.app d u).down))) =
        (expSwap T B.1.1).hom.app d (((rTopHomIso PT PB).hom.app d u).down.val.val) := hB
    rw [hB']
    exact hSwap.symm
  exact areHomotopic_of_enrichedKanNatTrans F G α hnat hα

/-! ### Section 3: Comparison 2 (`covariantHomLabel (op A_S)` ≃ `rexCoreEnrichedFunctor M_S`) -/

private theorem hasSimplicialHomotopyInverse_iff_geometric' {X Y : SSet.{u + 2}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    HasSimplicialHomotopyInverse f ↔ simplicialGeometricWeakEquivalences f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).symm.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).symm

/-- Postcomposition map `Core(Fun^{rex}(A, M₁)) ⟶ Core(Fun^{rex}(A, M₂))` along a right exact
functor `e : M₁ ⟶ M₂`. -/
private def rexPostcomp (A : SSet.{u + 1}) [A.Quasicategory] {M₁ M₂ : SSet.{u + 1}}
    [M₁.Quasicategory] [M₂.Quasicategory] (e : M₁ ⟶ M₂) (he : IsRightExact e) :
    rexFunctorCore A M₁ ⟶ rexFunctorCore A M₂ := by
  let : ((ihom A).obj M₁).Quasicategory := quasicategory_ihom _ _
  let : ((ihom A).obj M₂).Quasicategory := quasicategory_ihom _ _
  let : (rexFunctors A M₁ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (rexFunctors A M₂ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hSub : Subcomplex.range ((rexFunctors A M₁).ι ≫ (ihom A).map e) ≤ rexFunctors A M₂ := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    have hv : IsRightExact ((SSet.functionSpaceVertexEquiv A M₁).symm v.1) :=
      (mem_rexFunctors_zero v.1).1 v.2
    have hEq : (SSet.functionSpaceVertexEquiv A M₂).symm (((ihom A).map e).app (op ⦋0⦌) v.1) =
        (SSet.functionSpaceVertexEquiv A M₁).symm v.1 ≫ e := by
      apply (SSet.functionSpaceVertexEquiv A M₂).injective
      rw [Equiv.apply_symm_apply]
      have h1 : v.1 = SSet.functionSpaceVertexEquiv A M₁
          ((SSet.functionSpaceVertexEquiv A M₁).symm v.1) := (Equiv.apply_symm_apply _ _).symm
      conv_lhs => rw [h1]
      exact ihom_map_functionSpaceVertexEquiv e _
    change IsRightExact ((SSet.functionSpaceVertexEquiv A M₂).symm (((ihom A).map e).app (op ⦋0⦌) v.1))
    rw [hEq]
    exact hv.comp he
  exact equivalenceCoreMap (Subcomplex.lift ((rexFunctors A M₁).ι ≫ (ihom A).map e) hSub)

private theorem rexPostcomp_ι (A : SSet.{u + 1}) [A.Quasicategory] {M₁ M₂ : SSet.{u + 1}}
    [M₁.Quasicategory] [M₂.Quasicategory] (e : M₁ ⟶ M₂) (he : IsRightExact e) :
    rexPostcomp A e he ≫ (equivalenceCore _).ι ≫ (rexFunctors A M₂).ι =
      (equivalenceCore _).ι ≫ (rexFunctors A M₁).ι ≫ (ihom A).map e := by
  dsimp only [rexPostcomp]
  rw [← Category.assoc, equivalenceCoreMap_ι, Category.assoc]
  exact congrArg ((equivalenceCore _).ι ≫ ·) (Subcomplex.lift_ι _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem hasSimplicialHomotopyInverse_rexPostcomp (A : SSet.{u + 1}) [A.Quasicategory]
    {M₁ M₂ : SSet.{u + 1}} [M₁.Quasicategory] [M₂.Quasicategory]
    (e : M₁ ⟶ M₂) (he : SimplicialMap.IsCategoricalEquivalence e) :
    HasSimplicialHomotopyInverse
      (rexPostcomp A e (isKappaRightExact_of_isCategoricalEquivalence Cardinal.isRegular_aleph0 he)) := by
  let : ((ihom A).obj M₁).Quasicategory := quasicategory_ihom _ _
  let : ((ihom A).obj M₂).Quasicategory := quasicategory_ihom _ _
  let : (rexFunctors A M₁ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (rexFunctors A M₂ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let heRex : IsRightExact e :=
    isKappaRightExact_of_isCategoricalEquivalence Cardinal.isRegular_aleph0 he
  have hSub : Subcomplex.range ((rexFunctors A M₁).ι ≫ (ihom A).map e) ≤ rexFunctors A M₂ := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    have hv : IsRightExact ((SSet.functionSpaceVertexEquiv A M₁).symm v.1) :=
      (mem_rexFunctors_zero v.1).1 v.2
    have hEq : (SSet.functionSpaceVertexEquiv A M₂).symm (((ihom A).map e).app (op ⦋0⦌) v.1) =
        (SSet.functionSpaceVertexEquiv A M₁).symm v.1 ≫ e := by
      apply (SSet.functionSpaceVertexEquiv A M₂).injective
      rw [Equiv.apply_symm_apply]
      have h1 : v.1 = SSet.functionSpaceVertexEquiv A M₁
          ((SSet.functionSpaceVertexEquiv A M₁).symm v.1) := (Equiv.apply_symm_apply _ _).symm
      conv_lhs => rw [h1]
      exact ihom_map_functionSpaceVertexEquiv e _
    change IsRightExact ((SSet.functionSpaceVertexEquiv A M₂).symm (((ihom A).map e).app (op ⦋0⦌) v.1))
    rw [hEq]
    exact hv.comp heRex
  let g : (rexFunctors A M₁ : SSet.{u + 1}) ⟶ (rexFunctors A M₂ : SSet.{u + 1}) :=
    Subcomplex.lift ((rexFunctors A M₁).ι ≫ (ihom A).map e) hSub
  have hgCat : categoricalEquivalences g := by
    have hIhomCat : categoricalEquivalences ((ihom A).map e) :=
      he.categoricalEquivalences.ihom_map A
    have hIhomCrit :=
      (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
        ((ihom A).map e)).1 hIhomCat
    have hFFIhom : SimplicialMap.IsFullyFaithful ((ihom A).map e) :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
        hIhomCrit.2
    have hCompFF : SimplicialMap.IsFullyFaithful (g ≫ (rexFunctors A M₂).ι) := by
      rw [Subcomplex.lift_ι]
      exact fullyFaithful_comp _ _ (isFullyFaithful_fullSubcategory_ι _) hFFIhom
    have hFFg : SimplicialMap.IsFullyFaithful g :=
      isFullyFaithful_of_comp_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) hCompFF
    have hFF : ∀ x y : (rexFunctors A M₁ : SSet.{u + 1}) _⦋0⦌,
        HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y) :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
        hFFg
    have hEss : (mapHomotopyCategory g).EssSurj := by
      obtain ⟨e', he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he.categoricalEquivalences
      have he'Cat : categoricalEquivalences e' :=
        (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, he2, he1⟩
      have he'Rex : IsRightExact e' :=
        isKappaRightExact_of_isCategoricalEquivalence Cardinal.isRegular_aleph0
          (.of_categoricalEquivalences e' he'Cat)
      have hee'Hom : AreHomotopic (e ≫ e') (𝟙 M₁) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he1
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨x0, ⟨hxIso⟩⟩ := hIhomCrit.1.mem_essImage
        (HomotopyCategory.mk (HomotopyCategory.objEquiv y).1)
      let f0 : A ⟶ M₁ := (SSet.functionSpaceVertexEquiv A M₁).symm (HomotopyCategory.objEquiv x0)
      let f2 : A ⟶ M₂ := (SSet.functionSpaceVertexEquiv A M₂).symm (HomotopyCategory.objEquiv y).1
      have hHom : AreHomotopic (f0 ≫ e) f2 := by
        have hx0 : HomotopyCategory.objEquiv x0 = SSet.functionSpaceVertexEquiv A M₁ f0 :=
          (Equiv.apply_symm_apply _ _).symm
        have hImg : ((ihom A).map e).app (op ⦋0⦌) (HomotopyCategory.objEquiv x0) =
            SSet.functionSpaceVertexEquiv A M₂ (f0 ≫ e) := by
          rw [hx0]; exact ihom_map_functionSpaceVertexEquiv e f0
        have hy1 : (HomotopyCategory.objEquiv y).1 = SSet.functionSpaceVertexEquiv A M₂ f2 :=
          (Equiv.apply_symm_apply _ _).symm
        exact ⟨eqToIso (congrArg HomotopyCategory.mk hImg.symm) ≪≫ hxIso ≪≫
          eqToIso (congrArg HomotopyCategory.mk hy1)⟩
      have hf2Rex : IsRightExact f2 :=
        (mem_rexFunctors_zero (HomotopyCategory.objEquiv y).1).1 (HomotopyCategory.objEquiv y).2
      have hf0eRex : IsRightExact (f0 ≫ e) :=
        (isKappaRightExact_iff_of_functionSpaceIsoClass_eq
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom)).2 hf2Rex
      have hf0Hom : AreHomotopic ((f0 ≫ e) ≫ e') f0 := by
        have h1 : AreHomotopic (f0 ≫ (e ≫ e')) (f0 ≫ 𝟙 M₁) := hee'Hom.comp_left f0
        simpa only [Category.assoc, Category.comp_id] using h1
      have hf0Rex : IsRightExact f0 :=
        (isKappaRightExact_iff_of_functionSpaceIsoClass_eq
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hf0Hom)).1 (hf0eRex.comp he'Rex)
      let xMem : HomotopyCategory.objEquiv x0 ∈ (rexFunctors A M₁).obj (op ⦋0⦌) :=
        (mem_rexFunctors_zero _).2 hf0Rex
      let x : (rexFunctors A M₁ : SSet.{u + 1}).HomotopyCategory :=
        HomotopyCategory.mk ⟨HomotopyCategory.objEquiv x0, xMem⟩
      have hObj1 : (mapHomotopyCategory (rexFunctors A M₂).ι).obj ((mapHomotopyCategory g).obj x) =
          (mapHomotopyCategory ((ihom A).map e)).obj x0 := rfl
      have hObj2 : (mapHomotopyCategory (rexFunctors A M₂).ι).obj y =
          HomotopyCategory.mk (HomotopyCategory.objEquiv y).1 := rfl
      let gx : (rexFunctors A M₂ : SSet.{u + 1}) _⦋0⦌ :=
        g.app (op ⦋0⦌) ⟨HomotopyCategory.objEquiv x0, xMem⟩
      let yv : (rexFunctors A M₂ : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv y
      let isoAmb : HomotopyCategory.mk gx.1 ≅ HomotopyCategory.mk yv.1 :=
        eqToIso hObj1 ≪≫ hxIso ≪≫ eqToIso hObj2.symm
      obtain ⟨eAmb, heAmb⟩ := exists_edge_of_homotopyCategory_hom isoAmb.hom
      have heMem : eAmb.edge ∈ (rexFunctors A M₂).obj (op ⦋1⦌) := by
        intro i
        have hZero0 : ∀ j : Fin (⦋0⦌.len + 1), j = 0 := fun j ↦ by
          apply Fin.ext
          have hlt : j.val < 1 := by simpa only [SimplexCategory.len_mk] using j.isLt
          have h0 : (0 : Fin (⦋0⦌.len + 1)).val = 0 := by simp [SimplexCategory.len_mk]
          omega
        have hi : i = SimplexCategory.δ 1 ∨ i = SimplexCategory.δ 0 := by
          match hk : i.toOrderHom 0 with
          | ⟨0, _⟩ =>
            left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
            rw [hZero0 j]; exact hk
          | ⟨1, _⟩ =>
            right; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
            rw [hZero0 j]; exact hk
        rcases hi with rfl | rfl
        · have hEq : ((ihom A).obj M₂).map (SimplexCategory.δ 1).op eAmb.edge = gx.1 := eAmb.src_eq
          rw [hEq]
          exact (mem_rexFunctors_zero gx.1).1 gx.2
        · have hEq : ((ihom A).obj M₂).map (SimplexCategory.δ 0).op eAmb.edge = yv.1 := eAmb.tgt_eq
          rw [hEq]
          exact (mem_rexFunctors_zero yv.1).1 yv.2
      let eSub : Edge gx yv :=
        Edge.mk ⟨eAmb.edge, heMem⟩ (Subtype.ext eAmb.src_eq) (Subtype.ext eAmb.tgt_eq)
      have hIsoSub : IsIso (homMk eSub) := by
        rw [← isIso_homMk_mk'_iff']
        apply isIso_homMk_of_fullyFaithful_map (isFullyFaithful_fullSubcategory_ι _)
        change IsIso (homMk (Edge.mk' eAmb.edge))
        rw [isIso_homMk_mk'_iff', heAmb]
        infer_instance
      exact ⟨x, ⟨asIso (homMk eSub) ≪≫ eqToIso (Equiv.symm_apply_apply HomotopyCategory.objEquiv y)⟩⟩
    exact (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      g).2 ⟨hEss, hFF⟩
  exact hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hgCat

set_option backward.isDefEq.respectTransparency false in
/-- Strict isomorphism `U1(Core(Fun^{rex}(B, A))) ≅ Core(Fun^{rex}(B↑, A↑))` for small
quasicategories `A, B : SSet.{u}`. -/
private def rexULiftCoreIso (B A : SSet.{u}) [B.Quasicategory] [A.Quasicategory] :
    U1.obj (rexFunctorCore B A) ≅ rexFunctorCore (U1.obj B) (U1.obj A) := by
  let : (U1.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : (U1.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : ((ihom B).obj A).Quasicategory := quasicategory_ihom _ _
  let : ((ihom (U1.obj B)).obj (U1.obj A)).Quasicategory := quasicategory_ihom _ _
  let : (rexFunctors B A : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (rexFunctors (U1.obj B) (U1.obj A) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let embL : U1.obj (rexFunctorCore B A) ⟶ (ihom (U1.obj B)).obj (U1.obj A) :=
    U1.map ((equivalenceCore _).ι ≫ (rexFunctors B A).ι) ≫ simplicialULiftExpComparison B A
  let embR : rexFunctorCore (U1.obj B) (U1.obj A) ⟶ (ihom (U1.obj B)).obj (U1.obj A) :=
    (equivalenceCore _).ι ≫ (rexFunctors (U1.obj B) (U1.obj A)).ι
  have hIsoComp : IsIso (simplicialULiftExpComparison.{u, u + 1} B A) :=
    isIso_simplicialULiftExpComparison B A
  have : Mono embL := mono_comp (U1.map ((equivalenceCore _).ι ≫ (rexFunctors B A).ι))
    (simplicialULiftExpComparison.{u, u + 1} B A)
  have : Mono embR := mono_comp _ _
  have hRange : Subcomplex.range embL = Subcomplex.range embR := by
    ext n x
    constructor
    · rintro ⟨⟨y⟩, rfl⟩
      have hRex : (simplicialULiftExpComparison B A).app n (ULift.up y.val.val) ∈
          (rexFunctors (U1.obj B) (U1.obj A)).obj n := by
        intro i
        have hRex0 : IsRightExact ((SSet.functionSpaceVertexEquiv B A).symm
            (((ihom B).obj A).map i.op y.val.val)) := y.val.property i
        have hNat : ((ihom (U1.obj B)).obj (U1.obj A)).map i.op
              ((simplicialULiftExpComparison B A).app n (ULift.up y.val.val : (U1.obj ((ihom B).obj A)).obj n)) =
            (simplicialULiftExpComparison B A).app (op ⦋0⦌)
              (ULift.up (((ihom B).obj A).map i.op y.val.val)) :=
          (natTrans_naturality_app (simplicialULiftExpComparison B A) i.op
            (ULift.up y.val.val : (U1.obj ((ihom B).obj A)).obj n)).symm
        change IsRightExact ((SSet.functionSpaceVertexEquiv (U1.obj B) (U1.obj A)).symm
          (((ihom (U1.obj B)).obj (U1.obj A)).map i.op
            ((simplicialULiftExpComparison B A).app n (ULift.up y.val.val : (U1.obj ((ihom B).obj A)).obj n))))
        rw [hNat, simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply]
        exact (isRightExact_ulift_iff _).2 hRex0
      have hCore : (⟨(simplicialULiftExpComparison B A).app n (ULift.up y.val.val), hRex⟩ :
          (rexFunctors (U1.obj B) (U1.obj A) : SSet.{u + 1}).obj n) ∈
          (equivalenceCore (rexFunctors (U1.obj B) (U1.obj A) : SSet.{u + 1})).obj n := by
        have hK : (U1.obj (rexFunctorCore B A)).KanComplex :=
          (kanComplex_ulift_iff _).2 (kanComplex_rexFunctorCore B A)
        have hSub : Subcomplex.range embL ≤ rexFunctors (U1.obj B) (U1.obj A) := by
          refine range_le_fullSubcategory_of_vertices _ _ fun ⟨z⟩ ↦ ?_
          have hz : IsRightExact ((SSet.functionSpaceVertexEquiv B A).symm z.val.val) :=
            (mem_rexFunctors_zero _).1 z.val.property
          change IsRightExact ((SSet.functionSpaceVertexEquiv (U1.obj B) (U1.obj A)).symm
            ((simplicialULiftExpComparison B A).app (op ⦋0⦌)
              (ULift.up z.val.val : (U1.obj ((ihom B).obj A)) _⦋0⦌)))
          rw [simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply]
          exact (isRightExact_ulift_iff _).2 hz
        exact range_le_equivalenceCore_of_kanComplex (Subcomplex.lift embL hSub) _ ⟨ULift.up y, rfl⟩
      exact ⟨⟨⟨(simplicialULiftExpComparison B A).app n (ULift.up y.val.val), hRex⟩, hCore⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      let y0 : ((ihom B).obj A).obj n :=
        ((inv (simplicialULiftExpComparison.{u, u + 1} B A)).app n w.val.val).down
      have hInvApp := ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.inv_hom_id (simplicialULiftExpComparison.{u, u + 1} B A)) n) w.val.val
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hInvApp
      have hy0Eq : (simplicialULiftExpComparison.{u, u + 1} B A).app n (ULift.up y0) = w.val.val :=
        hInvApp
      have hy0Rex : y0 ∈ (rexFunctors B A).obj n := by
        intro i
        have hRexW : IsRightExact ((SSet.functionSpaceVertexEquiv (U1.obj B) (U1.obj A)).symm
            (((ihom (U1.obj B)).obj (U1.obj A)).map i.op w.val.val)) := w.val.property i
        have hNat : ((ihom (U1.obj B)).obj (U1.obj A)).map i.op w.val.val =
            (simplicialULiftExpComparison.{u, u + 1} B A).app (op ⦋0⦌)
              (ULift.up (((ihom B).obj A).map i.op y0)) := by
          rw [← hy0Eq]
          exact (natTrans_naturality_app (simplicialULiftExpComparison.{u, u + 1} B A) i.op (ULift.up y0)).symm
        rw [hNat, simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply] at hRexW
        exact (isRightExact_ulift_iff _).1 hRexW
      have hy0Core : (⟨y0, hy0Rex⟩ : (rexFunctors B A : SSet.{u}).obj n) ∈
          (equivalenceCore (rexFunctors B A : SSet.{u})).obj n := by
        let : (U1.obj ((ihom B).obj A)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
        intro e
        have hIsoW : IsIso (homMk (Edge.mk' ((rexFunctors (U1.obj B) (U1.obj A) : SSet.{u + 1}).map
            e.op w.val))) :=
          (isIso_homMk_iff_nonempty_invStruct _).2 (w.property e)
        have hIsoAmb : IsIso (homMk (Edge.mk' (((ihom (U1.obj B)).obj (U1.obj A)).map e.op w.val.val))) :=
          Functor.map_isIso (mapHomotopyCategory (rexFunctors (U1.obj B) (U1.obj A)).ι)
            (homMk (Edge.mk' ((rexFunctors (U1.obj B) (U1.obj A) : SSet.{u + 1}).map e.op w.val)))
        have hEdgeEq : ((ihom (U1.obj B)).obj (U1.obj A)).map e.op w.val.val =
            (simplicialULiftExpComparison.{u, u + 1} B A).app (op ⦋1⦌)
              (ULift.up (((ihom B).obj A).map e.op y0)) := by
          rw [← hy0Eq]
          exact (natTrans_naturality_app (simplicialULiftExpComparison.{u, u + 1} B A) e.op (ULift.up y0)).symm
        have hIsoU : IsIso (homMk (@Edge.mk' (U1.obj ((ihom B).obj A))
            (ULift.up (((ihom B).obj A).map e.op y0)))) := by
          have hInv := Functor.map_isIso
            (mapHomotopyCategory (inv (simplicialULiftExpComparison.{u, u + 1} B A)))
            (homMk (Edge.mk' (((ihom (U1.obj B)).obj (U1.obj A)).map e.op w.val.val)))
          have hHomInv := ConcreteCategory.congr_hom (NatTrans.congr_app
            (IsIso.hom_inv_id (simplicialULiftExpComparison.{u, u + 1} B A)) (op ⦋1⦌))
            (ULift.up (((ihom B).obj A).map e.op y0) : (U1.obj ((ihom B).obj A)) _⦋1⦌)
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hHomInv
          have hMap : (inv (simplicialULiftExpComparison.{u, u + 1} B A)).app (op ⦋1⦌)
              (((ihom (U1.obj B)).obj (U1.obj A)).map e.op w.val.val) =
              ULift.up (((ihom B).obj A).map e.op y0) := by
            rw [hEdgeEq]
            exact hHomInv
          change IsIso (homMk ((Edge.mk' (((ihom (U1.obj B)).obj (U1.obj A)).map e.op w.val.val)).map
            (inv (simplicialULiftExpComparison.{u, u + 1} B A)))) at hInv
          rw [← isIso_homMk_mk'_iff'] at hInv
          change IsIso (homMk (Edge.mk' ((inv (simplicialULiftExpComparison.{u, u + 1} B A)).app (op ⦋1⦌)
            (((ihom (U1.obj B)).obj (U1.obj A)).map e.op w.val.val)))) at hInv
          rwa [hMap] at hInv
        have hIsoBase : IsIso (homMk (Edge.mk' (((ihom B).obj A).map e.op y0))) :=
          (isIso_homMk_iff_nonempty_invStruct _).2 ((invStruct_ulift_iff.{u, u + 1}
            (((ihom B).obj A).map e.op y0)).1
            ((isIso_homMk_iff_nonempty_invStruct _).1 hIsoU))
        refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
        exact isIso_homMk_of_fullyFaithful_map (isFullyFaithful_fullSubcategory_ι _) _ hIsoBase
      exact ⟨ULift.up ⟨⟨y0, hy0Rex⟩, hy0Core⟩, hy0Eq⟩
  exact asIso (Subcomplex.toRange embL) ≪≫ Subcomplex.eqToIso hRange ≪≫
    (asIso (Subcomplex.toRange embR)).symm

private theorem rexULiftCoreIso_hom_comp (B A : SSet.{u}) [B.Quasicategory] [A.Quasicategory] :
    (rexULiftCoreIso B A).hom ≫ (equivalenceCore _).ι ≫ (rexFunctors (U1.obj B) (U1.obj A)).ι =
      U1.map ((equivalenceCore _).ι ≫ (rexFunctors B A).ι) ≫ simplicialULiftExpComparison B A := by
  let embR : rexFunctorCore (U1.obj B) (U1.obj A) ⟶ (ihom (U1.obj B)).obj (U1.obj A) :=
    (equivalenceCore (rexFunctors (U1.obj B) (U1.obj A) : SSet.{u + 1})).ι ≫
      (rexFunctors (U1.obj B) (U1.obj A)).ι
  have : Mono embR := mono_comp _ _
  dsimp only [rexULiftCoreIso]
  change Subcomplex.toRange _ ≫ (Subcomplex.eqToIso _).hom ≫ (asIso (Subcomplex.toRange embR)).inv ≫ embR = _
  have h1 : (asIso (Subcomplex.toRange embR)).inv ≫ embR = (Subcomplex.range embR).ι := by
    rw [Iso.inv_comp_eq]; exact (Subcomplex.toRange_ι embR).symm
  rw [h1, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem areHomotopic_covariantHomLabel_rexCore {M : SSet.{u + 1}} [M.Quasicategory]
    (A : catInfinityRexSimplicial.{u}) (e : U1.obj A.1.1 ⟶ M)
    (he : SimplicialMap.IsCategoricalEquivalence e) :
    AreHomotopic
      (liftedSimplicialNerveMap (covariantHomLabel kanComplex_rexOpSimplicial_hom (op (ULift.up A))))
      (liftedSimplicialNerveMap (rexCoreEnrichedFunctor M)) := by
  let : A.1.1.Quasicategory := A.1.2
  let : (U1.obj A.1.1).Quasicategory := (quasicategory_ulift_iff _).2 A.1.2
  let F := covariantHomLabel kanComplex_rexOpSimplicial_hom (op (ULift.up A))
  let G := rexCoreEnrichedFunctor M
  let heRex : IsRightExact e :=
    isKappaRightExact_of_isCategoricalEquivalence Cardinal.isRegular_aleph0 he
  let α : ∀ X : rexOpSimplicial.{u}, F.obj X ⟶ G.obj X := fun X ↦
    let B := X.unop.down
    letI : B.1.1.Quasicategory := B.1.2
    letI : (U1.obj B.1.1).Quasicategory := (quasicategory_ulift_iff _).2 B.1.2
    ObjectProperty.homMk (U2.map ((catInfinityRexHomIso B A).hom ≫ (rexULiftCoreIso B.1.1 A.1.1).hom ≫
      rexPostcomp (U1.obj B.1.1) e heRex))
  have hα : ∀ X : rexOpSimplicial.{u}, simplicialGeometricWeakEquivalences (α X).hom := fun X ↦ by
    let B := X.unop.down
    let : B.1.1.Quasicategory := B.1.2
    let : (U1.obj B.1.1).Quasicategory := (quasicategory_ulift_iff _).2 B.1.2
    have hPost : HasSimplicialHomotopyInverse (rexPostcomp (U1.obj B.1.1) e heRex) :=
      hasSimplicialHomotopyInverse_rexPostcomp (U1.obj B.1.1) e he
    have hPostG : simplicialGeometricWeakEquivalences (rexPostcomp (U1.obj B.1.1) e heRex) := by
      let : (rexFunctorCore (U1.obj B.1.1) (U1.obj A.1.1)).KanComplex := kanComplex_rexFunctorCore _ _
      let : (rexFunctorCore (U1.obj B.1.1) M).KanComplex := kanComplex_rexFunctorCore _ _
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
        ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hPost)
    have hPostU : simplicialGeometricWeakEquivalences (U2.map (rexPostcomp (U1.obj B.1.1) e heRex)) :=
      (simplicialGeometricWeakEquivalences_ulift_iff _).2 hPostG
    have hIsoU : simplicialGeometricWeakEquivalences
        (U2.map ((catInfinityRexHomIso B A).hom ≫ (rexULiftCoreIso B.1.1 A.1.1).hom)) :=
      MorphismProperty.of_isIso _ _
    change simplicialGeometricWeakEquivalences (U2.map ((catInfinityRexHomIso B A).hom ≫
      (rexULiftCoreIso B.1.1 A.1.1).hom ≫ rexPostcomp (U1.obj B.1.1) e heRex))
    rw [← Category.assoc, U2.map_comp]
    exact MorphismProperty.comp_mem _ _ _ hIsoU hPostU
  have hαComp : ∀ (B : catInfinityRexSimplicial.{u}),
      (α (op (ULift.up B))).hom ≫
        U2.map ((equivalenceCore _).ι ≫ (rexFunctors (U1.obj B.1.1) M).ι) =
      U2.map (homIncRex B A ≫ (ihom (U1.obj B.1.1)).map e) := fun B ↦ by
    let : B.1.1.Quasicategory := B.1.2
    let : (U1.obj B.1.1).Quasicategory := (quasicategory_ulift_iff _).2 B.1.2
    dsimp only [α, ObjectProperty.homMk]
    rw [← U2.map_comp]
    congr 1
    rw [Category.assoc, Category.assoc, rexPostcomp_ι]
    have hUL := rexULiftCoreIso_hom_comp B.1.1 A.1.1
    have hReassoc : (rexULiftCoreIso B.1.1 A.1.1).hom ≫
        (equivalenceCore _).ι ≫ (rexFunctors (U1.obj B.1.1) (U1.obj A.1.1)).ι ≫
          (ihom (U1.obj B.1.1)).map e =
        ((rexULiftCoreIso B.1.1 A.1.1).hom ≫ (equivalenceCore _).ι ≫
          (rexFunctors (U1.obj B.1.1) (U1.obj A.1.1)).ι) ≫ (ihom (U1.obj B.1.1)).map e := by
      simp only [Category.assoc]
    rw [hReassoc, hUL, ← Category.assoc, ← Category.assoc]
    have hHom : (catInfinityRexHomIso B A).hom ≫
        U1.map ((equivalenceCore _).ι ≫ (rexFunctors B.1.1 A.1.1).ι) ≫
        simplicialULiftExpComparison B.1.1 A.1.1 = homIncRex B A := by
      have h := catInfinityRexHomIso_hom_comp B A
      have hInc : rexCoreInclusion B.1.1 A.1.1 ≫ U1.map (equivalenceCore ((ihom B.1.1).obj A.1.1)).ι =
          U1.map ((equivalenceCore _).ι ≫ (rexFunctors B.1.1 A.1.1).ι) := by
        dsimp only [rexCoreInclusion]
        rw [← U1.map_comp, equivalenceCoreMap_ι]
      dsimp only [homIncRex]
      rw [← h, ← Category.assoc (rexCoreInclusion _ _), hInc]
    rw [Category.assoc (catInfinityRexHomIso B A).hom, hHom]
  have hnat : KanNatTransCond F G α := by
    intro X Y
    rcases X with ⟨⟨B⟩⟩
    rcases Y with ⟨⟨C⟩⟩
    let : B.1.1.Quasicategory := B.1.2
    let : C.1.1.Quasicategory := C.1.2
    let ιC := U2.map ((equivalenceCore (rexFunctors (U1.obj C.1.1) M : SSet.{u + 1})).ι ≫
      (rexFunctors (U1.obj C.1.1) M).ι)
    have : Mono ιC := U2.map_mono _
    have hCompSub : eComp SSet.{u + 1} C B A ≫ homIncRex C A =
        (homIncRex C B ⊗ₘ homIncRex B A) ≫
          MonoidalClosed.comp (U1.obj C.1.1) (U1.obj B.1.1) (U1.obj A.1.1) := by
      dsimp only [homIncRex]
      rw [← Category.assoc]
      have h1 : eComp SSet.{u + 1} C B A ≫ (vertexSpannedSubcomplex _).ι =
          ((vertexSpannedSubcomplex _).ι ⊗ₘ (vertexSpannedSubcomplex _).ι) ≫
            eComp SSet.{u + 1} C.1 B.1 A.1 := rfl
      rw [h1, Category.assoc, catInfinity.eComp_homInclusion, ← Category.assoc,
        tensorHom_comp_tensorHom]
    have hNatComp : MonoidalClosed.comp (U1.obj C.1.1) (U1.obj B.1.1) (U1.obj A.1.1) ≫
        (ihom (U1.obj C.1.1)).map e =
        (𝟙 _ ⊗ₘ (ihom (U1.obj B.1.1)).map e) ≫
          MonoidalClosed.comp (U1.obj C.1.1) (U1.obj B.1.1) M := by
      apply uncurry_injective
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨c, p, q⟩; rfl
    apply uncurry_injective
    apply (cancel_mono ιC).1
    let XA : rexOpSimplicial.{u} := op (ULift.up A)
    let XB : rexOpSimplicial.{u} := op (ULift.up B)
    let XC : rexOpSimplicial.{u} := op (ULift.up C)
    have hUncL : uncurry ((F.map XB XC ⊗ₘ eHomEquiv SSet.{u + 2} (α XC)) ≫
        eComp SSet.{u + 2} (F.obj XB) (F.obj XC) (G.obj XC)) =
        (α_ (F.obj XB).obj (XB ⟶[SSet.{u + 2}] XC) (𝟙_ SSet.{u + 2})).inv ≫
        (eComp SSet.{u + 2} XA XB XC ▷ 𝟙_ SSet.{u + 2}) ≫
        (ρ_ _).hom ≫ (α XC).hom := by
      rw [eHomEquiv_kanCat_eq]
      exact uncurry_tensorHom_comp (eComp SSet.{u + 2} XA XB XC) ((ρ_ _).hom ≫ (α XC).hom)
    have hUncR : uncurry ((β_ (XB ⟶[SSet.{u + 2}] XC) (𝟙_ SSet.{u + 2})).hom ≫
        (eHomEquiv SSet.{u + 2} (α XB) ⊗ₘ G.map XB XC) ≫
        eComp SSet.{u + 2} (F.obj XB) (G.obj XB) (G.obj XC)) =
        ((F.obj XB).obj ◁ (β_ (XB ⟶[SSet.{u + 2}] XC) (𝟙_ SSet.{u + 2})).hom) ≫
        (α_ (F.obj XB).obj (𝟙_ SSet.{u + 2}) (XB ⟶[SSet.{u + 2}] XC)).inv ≫
        (((ρ_ _).hom ≫ (α XB).hom) ▷ (XB ⟶[SSet.{u + 2}] XC)) ≫
        (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp C B M) := by
      rw [uncurry_natural_left]
      congr 1
      dsimp only [G, rexCoreEnrichedFunctor]
      rw [eHomEquiv_kanCat_eq]
      exact uncurry_tensorHom_comp ((ρ_ _).hom ≫ (α XB).hom)
        ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) M)) (U2.obj (C ⟶[SSet.{u + 1}] B))).hom ≫
          Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp C B M))
    change uncurry ((F.map XB XC ⊗ₘ eHomEquiv SSet.{u + 2} (α XC)) ≫
        eComp SSet.{u + 2} (F.obj XB) (F.obj XC) (G.obj XC)) ≫ ιC =
      uncurry ((β_ (XB ⟶[SSet.{u + 2}] XC) (𝟙_ SSet.{u + 2})).hom ≫
        (eHomEquiv SSet.{u + 2} (α XB) ⊗ₘ G.map XB XC) ≫
        eComp SSet.{u + 2} (F.obj XB) (G.obj XB) (G.obj XC)) ≫ ιC
    rw [hUncL, hUncR]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨g⟩, ⟨f⟩, _⟩
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_whiskerLeft_app,
      sset_braiding_app, sset_associator_inv_app]
    apply ULift.ext
    have hL' := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hαComp C) d)
      (ULift.up ((eComp SSet.{u + 1} C B A).app d (f, g)) : (F.obj XC).obj.obj d))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hL'
    have hCompCA : (homIncRex C A).app d ((eComp SSet.{u + 1} C B A).app d (f, g)) =
        (MonoidalClosed.comp (U1.obj C.1.1) (U1.obj B.1.1) (U1.obj A.1.1)).app d
          ((homIncRex C B).app d f, (homIncRex B A).app d g) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hCompSub d)
        ((f, g) : ((C ⟶[SSet.{u + 1}] B) ⊗ (B ⟶[SSet.{u + 1}] A)).obj d)
    have hB' := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hαComp B) d)
      (ULift.up g : (F.obj XB).obj.obj d))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hB'
    have hR' := ConcreteCategory.congr_hom (NatTrans.congr_app (rexPrecomp_ι C B M) d)
      ((f, ((α XB).hom.app d (ULift.up g : (F.obj XB).obj.obj d)).down) :
        ((C ⟶[SSet.{u + 1}] B) ⊗ rexFunctorCore (U1.obj B.1.1) M).obj d)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app] at hR'
    have hGoalEq : (ιC.app d ((α XC).hom.app d
          (ULift.up ((eComp SSet.{u + 1} C B A).app d (f, g)) : (F.obj XC).obj.obj d))).down =
        (ιC.app d (U2.map (rexPrecomp C B M) |>.app d
          (ULift.up (f, ((α XB).hom.app d (ULift.up g : (F.obj XB).obj.obj d)).down)))).down := by
      have hL'' : (ιC.app d ((α XC).hom.app d
          (ULift.up ((eComp SSet.{u + 1} C B A).app d (f, g)) : (F.obj XC).obj.obj d))).down =
          ((ihom (U1.obj C.1.1)).map e).app d
            ((homIncRex C A).app d ((eComp SSet.{u + 1} C B A).app d (f, g))) := hL'
      have hB'' : (rexFunctors (U1.obj B.1.1) M).ι.app d
          ((equivalenceCore _).ι.app d
            (((α XB).hom.app d (ULift.up g : (F.obj XB).obj.obj d)).down)) =
          ((ihom (U1.obj B.1.1)).map e).app d ((homIncRex B A).app d g) := hB'
      rw [hL'', hCompCA]
      change _ = (rexFunctors (U1.obj C.1.1) M).ι.app d
        ((equivalenceCore _).ι.app d
          ((rexPrecomp C B M).app d (f, ((α XB).hom.app d (ULift.up g : (F.obj XB).obj.obj d)).down)))
      rw [hR', hB'']
      have hNatApp := ConcreteCategory.congr_hom (NatTrans.congr_app hNatComp d)
        (((homIncRex C B).app d f, (homIncRex B A).app d g) :
          (((ihom (U1.obj C.1.1)).obj (U1.obj B.1.1)) ⊗
            ((ihom (U1.obj B.1.1)).obj (U1.obj A.1.1))).obj d)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app] at hNatApp
      exact hNatApp
    have hCompOp : (eComp SSet.{u + 2} XA XB XC).app d (ULift.up g, ULift.up f) =
        ULift.up ((eComp SSet.{u + 1} C B A).app d (f, g)) := by
      change (U2.map (eComp SSet.{u + 1} C B A)).app d
          ((Functor.LaxMonoidal.μ U2 _ _).app d
            ((β_ (U2.obj (B ⟶[SSet.{u + 1}] A)) (U2.obj (C ⟶[SSet.{u + 1}] B))).hom.app d
              (ULift.up g, ULift.up f))) = _
      rw [sset_braiding_app, ulift_μ_app]; rfl
    change (ιC.app d ((α XC).hom.app d
        ((eComp SSet.{u + 2} XA XB XC).app d (ULift.up g, ULift.up f)))).down =
      (ιC.app d ((U2.map (rexPrecomp C B M)).app d
        ((Functor.LaxMonoidal.μ U2 (C ⟶[SSet.{u + 1}] B) (rexFunctorCore (U1.obj B.1.1) M)).app d
          (ULift.up f, (α XB).hom.app d (ULift.up g : (F.obj XB).obj.obj d))))).down
    generalize ((α XB).hom.app d (ULift.up g : (F.obj XB).obj.obj d)) = z at hGoalEq ⊢
    rcases z with ⟨z'⟩
    rw [hCompOp, ulift_μ_app]
    exact hGoalEq
  exact areHomotopic_of_enrichedKanNatTrans F G α hnat hα

/-! ### Section 4: Filtered colimit in `Fun((Cat_∞^{rex})ᵒᵖ, 𝒮)` and pullback preservation -/

private theorem admitsFiniteColimits_corepTopos {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) :
    let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    AdmitsFiniteColimits (corepTopos hT : SSet.{u + 1}) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : T.op.Quasicategory := quasicategory_op
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hTopOp : AdmitsFiniteColimits T.op := by
    intro K hK d
    have : FunctorToTypes.Small.{u} K := fun n ↦ by
      have : Finite (K.obj n) := inferInstance
      infer_instance
    exact HigherToposTheory.FilteredToposCartesianSections.IsInfinityTopos.admitsSmallLimits hT d
  exact (admitsFiniteColimits_iff_of_categoricalEquivalences
    (isCategoricalEquivalence_corepEquiv hT).categoricalEquivalences).1 hTopOp

private theorem isLocallySmall_corepTopos {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) :
    let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∀ x y : (corepTopos hT : SSet.{u + 1}) _⦋0⦌,
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : T.op.Quasicategory := quasicategory_op
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hSmallOfGeom : ∀ {X Y : SSet.{u + 1}} [X.KanComplex] [Y.KanComplex]
      (f : X ⟶ Y), simplicialGeometricWeakEquivalences f →
      IsEssentiallySmallSpace.{u} Y → IsEssentiallySmallSpace.{u} X := by
    intro X Y _ _ f hf hY
    obtain ⟨K, hKSmall, hKKan, g, hg⟩ := hY
    have hfInv : HasSimplicialHomotopyInverse f :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
    obtain ⟨f', hf'⟩ := hfInv
    have hf'Inv : HasSimplicialHomotopyInverse f' := ⟨f, hf'.symm⟩
    have hf'Geom : simplicialGeometricWeakEquivalences f' :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f').2
        ((isIso_toKanHomotopyCategory_map_iff_of_kan f').2 hf'Inv)
    exact ⟨K, hKSmall, hKKan, g ≫ f', MorphismProperty.comp_mem _ _ _ hg hf'Geom⟩
  obtain ⟨e, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse (corepEquiv hT)).1
    (isCategoricalEquivalence_corepEquiv hT).categoricalEquivalences
  have heCat : categoricalEquivalences e :=
    (categoricalEquivalences_iff_exists_inverse e).2 ⟨corepEquiv hT, he2, he1⟩
  have heCrit :=
    (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      e).1 heCat
  dsimp only
  intro x y
  have hFFe : SimplicialMap.IsFullyFaithful e :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap e).2
      heCrit.2
  have hMap1 : HasSimplicialHomotopyInverse (rightMappingSpaceMap e x y) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap e).1 hFFe x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hGeom1 : simplicialGeometricWeakEquivalences (rightMappingSpaceMap e x y) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hMap1)
  refine hSmallOfGeom (rightMappingSpaceMap e x y) hGeom1 ?_
  let a := opObjEquiv (e.app (op ⦋0⦌) y)
  let b := opObjEquiv (e.app (op ⦋0⦌) x)
  have ha : opObjEquiv.symm a = e.app (op ⦋0⦌) y := Equiv.symm_apply_apply _ _
  have hb : opObjEquiv.symm b = e.app (op ⦋0⦌) x := Equiv.symm_apply_apply _ _
  have hLocalT : IsEssentiallySmallSpace.{u} (rightMappingSpace a b) :=
    isLocallySmall_of_isInfinityTopos hT a b
  obtain ⟨m, hm⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace
    (C := T) a b
  let : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  let : (leftMappingSpace a b).KanComplex := leftMappingSpace_kanComplex a b
  obtain ⟨m', hm'⟩ := hm
  have hm'Inv : HasSimplicialHomotopyInverse m' := ⟨m, hm'.symm⟩
  have hm'Geom : simplicialGeometricWeakEquivalences m' :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hm'Inv)
  have hLeftSmall : IsEssentiallySmallSpace.{u} (leftMappingSpace a b) :=
    hSmallOfGeom m' hm'Geom hLocalT
  obtain ⟨K, hKSmall, hKKan, g, hg⟩ := hLeftSmall
  let : FunctorToTypes.Small.{u} K.op := fun n ↦
    small_of_injective (SSet.opObjEquiv (X := K) (n := n)).injective
  let : K.op.KanComplex := kanComplex_op
  have hIso1 : (leftMappingSpace a b).op ≅
      LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm b) (opObjEquiv.symm a) :=
    LeanFormalizations.Quasicategories.leftMappingSpaceOpIso a b
  have hIso2 : LeanFormalizations.Quasicategories.rightMappingSpace (opObjEquiv.symm b) (opObjEquiv.symm a) ≅
      rightMappingSpace (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y) :=
    eqToIso (by rw [ha, hb]) ≪≫ (rightMappingSpaceIso (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y)).symm
  have hOpG : simplicialGeometricWeakEquivalences (opFunctor.map g) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff g).2 hg
  exact ⟨K.op, inferInstance, inferInstance, opFunctor.map g ≫ (hIso1 ≪≫ hIso2).hom,
    MorphismProperty.comp_mem _ _ _ hOpG (MorphismProperty.of_isIso _ _)⟩

section FilteredPullback

variable {C : SSet.{u + 1}} [C.Quasicategory]

private abbrev StageIdx (C : SSet.{u + 1}) : Type (u + 2) :=
  ULift.{u + 2} (ClosedSmallRexSubcat C)

private def stageObjFunctor : OrdinaryRightCone (StageIdx C) ⥤ SSet.{u + 1} :=
  Join.mkFunctor
    { obj := fun S ↦ (subcatOfSet C S.down.1 : SSet.{u + 1})
      map := fun {S₁ S₂} f ↦
        Subcomplex.homOfLE (fun _ _ hx i ↦ leOfHom f (hx i))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
    ((Functor.const _).obj C)
    { app := fun p ↦ (subcatOfSet C p.1.down.1).ι
      naturality := fun {p q} f ↦ by
        have hSub : subcatOfSet C p.1.down.1 ≤ subcatOfSet C q.1.down.1 :=
          fun _ _ hx i ↦ leOfHom f.1 (hx i)
        change Subcomplex.homOfLE hSub ≫ (subcatOfSet C q.1.down.1).ι =
          (subcatOfSet C p.1.down.1).ι ≫ 𝟙 C
        rw [Subcomplex.homOfLE_ι hSub, Category.comp_id] }

private def stageObj (p : OrdinaryRightCone (StageIdx C)) : SSet.{u + 1} :=
  (stageObjFunctor (C := C)).obj p

private theorem stageObj_quasicategory (p : OrdinaryRightCone (StageIdx C)) :
    (stageObj p).Quasicategory := by
  cases p with
  | left S => exact fullSubcategory_quasicategory _
  | right _ => exact ‹C.Quasicategory›

private def stageIncl {p q : OrdinaryRightCone (StageIdx C)} (f : p ⟶ q) :
    stageObj p ⟶ stageObj q :=
  (stageObjFunctor (C := C)).map f

omit [C.Quasicategory] in
private theorem stageIncl_id (p : OrdinaryRightCone (StageIdx C)) :
    stageIncl (𝟙 p) = 𝟙 (stageObj p) :=
  (stageObjFunctor (C := C)).map_id p

omit [C.Quasicategory] in
private theorem stageIncl_comp {p q r : OrdinaryRightCone (StageIdx C)}
    (f : p ⟶ q) (g : q ⟶ r) :
    stageIncl (f ≫ g) = stageIncl f ≫ stageIncl g :=
  (stageObjFunctor (C := C)).map_comp f g

private theorem stageIncl_isRightExact {p q : OrdinaryRightCone (StageIdx C)} (f : p ⟶ q) :
    IsRightExact (stageIncl f) := by
  cases p with
  | left S₁ =>
    cases q with
    | left S₂ =>
      let : (subcatOfSet C S₁.down.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
      have h1 : stageIncl f ≫ (subcatOfSet C S₂.down.1).ι = (subcatOfSet C S₁.down.1).ι := by
        have hTerm : f ≫ (OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (Join.left S₂) =
            (OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (Join.left S₁) :=
          (OrdinaryRightCone.apexIsTerminal (StageIdx C)).hom_ext _ _
        have hMap := congrArg (stageObjFunctor (C := C)).map hTerm
        rw [CategoryTheory.Functor.map_comp] at hMap
        exact hMap
      exact (isRightExact_iff_comp_closedSubcat_ι S₂.down (admitsFiniteColimits_closedSubcat S₁.down)
        (stageIncl f)).2 (h1.symm ▸ isRightExact_closedSubcat_ι S₁.down)
    | right _ => exact isRightExact_closedSubcat_ι S₁.down
  | right _ =>
    cases q with
    | left _ => exact PEmpty.elim f
    | right _ => exact isRightExact_id C

private def stageKanFunctor (X : rexOpSimplicial.{u}) :
    OrdinaryRightCone (StageIdx C) ⥤ KanCat.{u + 2} where
  obj p :=
    letI : (stageObj p).Quasicategory := stageObj_quasicategory p
    ⟨U2.obj (rexFunctorCore (U1.obj X.unop.down.1.1) (stageObj p)),
      (kanComplex_ulift_iff _).2 (kanComplex_rexFunctorCore _ _)⟩
  map {p q} f :=
    letI : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    letI : (U1.obj X.unop.down.1.1).Quasicategory := (quasicategory_ulift_iff _).2 X.unop.down.1.2
    letI : (stageObj p).Quasicategory := stageObj_quasicategory p
    letI : (stageObj q).Quasicategory := stageObj_quasicategory q
    ObjectProperty.homMk (U2.map (rexPostcomp (U1.obj X.unop.down.1.1) (stageIncl f)
      (stageIncl_isRightExact f)))
  map_id p := by
    let : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    let : (U1.obj X.unop.down.1.1).Quasicategory := (quasicategory_ulift_iff _).2 X.unop.down.1.2
    let : (stageObj p).Quasicategory := stageObj_quasicategory p
    ext1
    have : Mono ((equivalenceCore (rexFunctors (U1.obj X.unop.down.1.1) (stageObj p) :
        SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj X.unop.down.1.1) (stageObj p)).ι) :=
      mono_rexCoreToFun _ _
    have : Mono (U2.map ((equivalenceCore (rexFunctors (U1.obj X.unop.down.1.1) (stageObj p) :
        SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj X.unop.down.1.1) (stageObj p)).ι)) :=
      U2.map_mono _
    apply (cancel_mono (U2.map ((equivalenceCore (rexFunctors (U1.obj X.unop.down.1.1) (stageObj p) :
      SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj X.unop.down.1.1) (stageObj p)).ι))).1
    change U2.map (rexPostcomp _ (stageIncl (𝟙 p)) _) ≫ U2.map _ = 𝟙 _ ≫ U2.map _
    rw [← U2.map_comp, rexPostcomp_ι, stageIncl_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
  map_comp {p q r} f g := by
    let : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    let : (U1.obj X.unop.down.1.1).Quasicategory := (quasicategory_ulift_iff _).2 X.unop.down.1.2
    let : (stageObj p).Quasicategory := stageObj_quasicategory p
    let : (stageObj q).Quasicategory := stageObj_quasicategory q
    let : (stageObj r).Quasicategory := stageObj_quasicategory r
    ext1
    have : Mono ((equivalenceCore (rexFunctors (U1.obj X.unop.down.1.1) (stageObj r) :
        SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj X.unop.down.1.1) (stageObj r)).ι) :=
      mono_rexCoreToFun _ _
    have : Mono (U2.map ((equivalenceCore (rexFunctors (U1.obj X.unop.down.1.1) (stageObj r) :
        SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj X.unop.down.1.1) (stageObj r)).ι)) :=
      U2.map_mono _
    apply (cancel_mono (U2.map ((equivalenceCore (rexFunctors (U1.obj X.unop.down.1.1) (stageObj r) :
      SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj X.unop.down.1.1) (stageObj r)).ι))).1
    change U2.map (rexPostcomp _ (stageIncl (f ≫ g)) _) ≫ U2.map _ =
      (U2.map (rexPostcomp _ (stageIncl f) _) ≫ U2.map (rexPostcomp _ (stageIncl g) _)) ≫ U2.map _
    rw [Category.assoc, ← U2.map_comp, ← U2.map_comp, ← U2.map_comp, rexPostcomp_ι, rexPostcomp_ι]
    congr 1
    have hAssoc : rexPostcomp (U1.obj X.unop.down.1.1) (stageIncl f) (stageIncl_isRightExact f) ≫
        (equivalenceCore _).ι ≫ (rexFunctors _ _).ι ≫
          (ihom (U1.obj X.unop.down.1.1)).map (stageIncl g) =
      (rexPostcomp (U1.obj X.unop.down.1.1) (stageIncl f) (stageIncl_isRightExact f) ≫
        (equivalenceCore _).ι ≫ (rexFunctors _ _).ι) ≫
        (ihom (U1.obj X.unop.down.1.1)).map (stageIncl g) := by
      simp only [Category.assoc]
    rw [hAssoc, rexPostcomp_ι, stageIncl_comp, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rexCore_stageIncl_comm {p q : OrdinaryRightCone (StageIdx C)} (f : p ⟶ q)
    (X Y : rexOpSimplicial.{u}) :
    letI : (stageObj p).Quasicategory := stageObj_quasicategory p
    letI : (stageObj q).Quasicategory := stageObj_quasicategory q
    ((rexCoreEnrichedFunctor (stageObj p)).map X Y ⊗ₘ
        eHomEquiv SSet.{u + 2} ((stageKanFunctor (C := C) Y).map f)) ≫
      eComp SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj p)).obj X)
        ((rexCoreEnrichedFunctor (stageObj p)).obj Y)
        ((rexCoreEnrichedFunctor (stageObj q)).obj Y) =
    (β_ (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).hom ≫
      (eHomEquiv SSet.{u + 2} ((stageKanFunctor (C := C) X).map f) ⊗ₘ
        (rexCoreEnrichedFunctor (stageObj q)).map X Y) ≫
      eComp SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj p)).obj X)
        ((rexCoreEnrichedFunctor (stageObj q)).obj X)
        ((rexCoreEnrichedFunctor (stageObj q)).obj Y) := by
  let A := Y.unop.down
  let B := X.unop.down
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  let : (U1.obj A.1.1).Quasicategory := (quasicategory_ulift_iff _).2 A.1.2
  let : (U1.obj B.1.1).Quasicategory := (quasicategory_ulift_iff _).2 B.1.2
  let : (stageObj p).Quasicategory := stageObj_quasicategory p
  let : (stageObj q).Quasicategory := stageObj_quasicategory q
  let ιAq := U2.map ((equivalenceCore (rexFunctors (U1.obj A.1.1) (stageObj q) :
      SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj A.1.1) (stageObj q)).ι)
  have : Mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) (stageObj q) :
      SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj A.1.1) (stageObj q)).ι) :=
    mono_rexCoreToFun _ _
  have : Mono ιAq := U2.map_mono _
  apply uncurry_injective
  apply (cancel_mono ιAq).1
  rw [eHomEquiv_kanCat_eq, eHomEquiv_kanCat_eq]
  have hUncL : uncurry (((rexCoreEnrichedFunctor (stageObj p)).map X Y ⊗ₘ
      curry ((ρ_ _).hom ≫ ((stageKanFunctor (C := C) Y).map f).hom)) ≫
      eComp SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj p)).obj X)
        ((rexCoreEnrichedFunctor (stageObj p)).obj Y)
        ((rexCoreEnrichedFunctor (stageObj q)).obj Y)) =
      (α_ _ _ _).inv ≫
      (((β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj p))) ▷
        𝟙_ SSet.{u + 2}) ≫
      (ρ_ _).hom ≫ ((stageKanFunctor (C := C) Y).map f).hom :=
    uncurry_tensorHom_comp
      ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) (stageObj p))) (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
        Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj p)))
      ((ρ_ _).hom ≫ ((stageKanFunctor (C := C) Y).map f).hom)
  have hUncR : uncurry ((β_ (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).hom ≫
      (curry ((ρ_ _).hom ≫ ((stageKanFunctor (C := C) X).map f).hom) ⊗ₘ
        (rexCoreEnrichedFunctor (stageObj q)).map X Y) ≫
      eComp SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj p)).obj X)
        ((rexCoreEnrichedFunctor (stageObj q)).obj X)
        ((rexCoreEnrichedFunctor (stageObj q)).obj Y)) =
      (_ ◁ (β_ (X ⟶[SSet.{u + 2}] Y) (𝟙_ SSet.{u + 2})).hom) ≫
      (α_ _ _ _).inv ≫
      (((ρ_ _).hom ≫ ((stageKanFunctor (C := C) X).map f).hom) ▷ (X ⟶[SSet.{u + 2}] Y)) ≫
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj q)) := by
    rw [uncurry_natural_left]
    congr 1
    exact uncurry_tensorHom_comp
      ((ρ_ _).hom ≫ ((stageKanFunctor (C := C) X).map f).hom)
      ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) (stageObj q))) (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
        Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj q)))
  rw [hUncL, hUncR]
  simp only [Category.assoc]
  refine uncurry_kanNatTrans_eq
    ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) (stageObj p)))
        (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
      Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj p)))
    (((stageKanFunctor (C := C) Y).map f).hom ≫ ιAq)
    ((stageKanFunctor (C := C) X).map f).hom
    ((β_ (U2.obj (rexFunctorCore (U1.obj B.1.1) (stageObj q)))
        (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
      Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj q)) ≫ ιAq) ?_
  change ((β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj p))) ≫
      U2.map (rexPostcomp (U1.obj A.1.1) (stageIncl f) (stageIncl_isRightExact f)) ≫
      U2.map ((equivalenceCore _).ι ≫ (rexFunctors (U1.obj A.1.1) (stageObj q)).ι) =
    (U2.map (rexPostcomp (U1.obj B.1.1) (stageIncl f) (stageIncl_isRightExact f)) ▷
        U2.obj (A ⟶[SSet.{u + 1}] B)) ≫
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (rexPrecomp A B (stageObj q)) ≫
      U2.map ((equivalenceCore _).ι ≫ (rexFunctors (U1.obj A.1.1) (stageObj q)).ι)
  rw [← Category.assoc (_ ▷ _), braiding_naturality_left]
  simp only [Category.assoc]
  rw [← Category.assoc (_ ◁ _), Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc, ← U2.map_comp]
  congr 2

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Strict enriched bifunctor `rexOpSimplicial × OrdinaryRightCone(StageIdx C) ⟶ KanCat.{u + 2}`. -/
private def rexStageProductEnriched :
    EnrichedFunctor SSet.{u + 2}
      (SimplicialCategoryProduct.obj rexOpSimplicial.{u}
        (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C)))))
      KanCat.{u + 2} where
  obj xp :=
    letI : (stageObj xp.2).Quasicategory := stageObj_quasicategory xp.2
    (rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1
  map xp yq :=
    letI : (stageObj xp.2).Quasicategory := stageObj_quasicategory xp.2
    letI : (stageObj yq.2).Quasicategory := stageObj_quasicategory yq.2
    ((rexCoreEnrichedFunctor (stageObj xp.2)).map xp.1 yq.1 ⊗ₘ
      (ordinaryFunctorEnriched (stageKanFunctor (C := C) yq.1)).map xp.2 yq.2) ≫
    eComp SSet.{u + 2}
      ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1)
      ((rexCoreEnrichedFunctor (stageObj xp.2)).obj yq.1)
      ((rexCoreEnrichedFunctor (stageObj yq.2)).obj yq.1)
  map_id xp := by
    let : (stageObj xp.2).Quasicategory := stageObj_quasicategory xp.2
    change (lift (eId SSet.{u + 2} xp.1) (eId SSet.{u + 2} xp.2)) ≫
      ((rexCoreEnrichedFunctor (stageObj xp.2)).map xp.1 xp.1 ⊗ₘ
        (ordinaryFunctorEnriched (stageKanFunctor (C := C) xp.1)).map xp.2 xp.2) ≫ _ = _
    have hLift : lift (eId SSet.{u + 2} xp.1) (eId SSet.{u + 2} xp.2) =
        (λ_ (𝟙_ SSet.{u + 2})).inv ≫ (eId SSet.{u + 2} xp.1 ⊗ₘ eId SSet.{u + 2} xp.2) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hT := tensorHom_comp_tensorHom (eId SSet.{u + 2} xp.1) (eId SSet.{u + 2} xp.2)
      ((rexCoreEnrichedFunctor (stageObj xp.2)).map xp.1 xp.1)
      ((ordinaryFunctorEnriched (stageKanFunctor (C := C) xp.1)).map xp.2 xp.2)
    rw [hLift, Category.assoc, ← Category.assoc (eId SSet.{u + 2} xp.1 ⊗ₘ eId SSet.{u + 2} xp.2),
      hT, (rexCoreEnrichedFunctor (stageObj xp.2)).map_id xp.1,
      (ordinaryFunctorEnriched (stageKanFunctor (C := C) xp.1)).map_id xp.2]
    have hId := e_id_comp SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1)
      ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1)
    have h1 : (λ_ (𝟙_ SSet.{u + 2})).inv ≫
        (eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1) ⊗ₘ
         eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1)) ≫
        eComp SSet.{u + 2} _ _ _ =
        eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1) := by
      rw [tensorHom_def', ← Category.assoc, ← Category.assoc]
      have : (λ_ (𝟙_ SSet.{u + 2})).inv ≫
          (𝟙_ SSet.{u + 2} ◁ eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1)) =
          eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1) ≫ (λ_ _).inv := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [this, Category.assoc (eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj xp.2)).obj xp.1)),
        Category.assoc, Category.assoc, hId, Category.comp_id]
    exact h1
  map_comp xp yq zr := by
    let : (stageObj xp.2).Quasicategory := stageObj_quasicategory xp.2
    let : (stageObj yq.2).Quasicategory := stageObj_quasicategory yq.2
    let : (stageObj zr.2).Quasicategory := stageObj_quasicategory zr.2
    apply uncurry_injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨h, ⟨g₁, f₁⟩, ⟨g₂, f₂⟩⟩
    let Fp := rexCoreEnrichedFunctor (stageObj xp.2)
    let Fq := rexCoreEnrichedFunctor (stageObj yq.2)
    let φ₁ : (show OrdinaryRightCone (StageIdx C) from xp.2) ⟶
        (show OrdinaryRightCone (StageIdx C) from yq.2) := f₁
    let φ₂ : (show OrdinaryRightCone (StageIdx C) from yq.2) ⟶
        (show OrdinaryRightCone (StageIdx C) from zr.2) := f₂
    have hCompP : ((stageKanFunctor (C := C) zr.1).map (φ₁ ≫ φ₂)).hom =
        ((stageKanFunctor (C := C) zr.1).map φ₁).hom ≫
          ((stageKanFunctor (C := C) zr.1).map φ₂).hom := by
      rw [Functor.map_comp]; rfl
    have hComm' : ((stageKanFunctor (C := C) zr.1).map φ₁).hom.app d
        ((uncurry (Fp.map yq.1 zr.1)).app d
          ((uncurry (Fp.map xp.1 yq.1)).app d (h, g₁), g₂)) =
        (uncurry (Fq.map yq.1 zr.1)).app d
          (((stageKanFunctor (C := C) yq.1).map φ₁).hom.app d
            ((uncurry (Fp.map xp.1 yq.1)).app d (h, g₁)), g₂) := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg uncurry (rexCore_stageIncl_comm φ₁ yq.1 zr.1)) d)
        (((uncurry (Fp.map xp.1 yq.1)).app d (h, g₁), (g₂, PUnit.unit)) :
          ((Fp.obj yq.1).obj ⊗ ((yq.1 ⟶[SSet.{u + 2}] zr.1) ⊗ 𝟙_ SSet.{u + 2})).obj d)
      exact hc
    have hL : (uncurry (Fp.map xp.1 zr.1)).app d (h, (eComp SSet.{u + 2} xp.1 yq.1 zr.1).app d (g₁, g₂)) =
        (uncurry (Fp.map yq.1 zr.1)).app d ((uncurry (Fp.map xp.1 yq.1)).app d (h, g₁), g₂) := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg uncurry (Fp.map_comp xp.1 yq.1 zr.1)) d)
        ((h, (g₁, g₂)) : ((Fp.obj xp.1).obj ⊗ ((xp.1 ⟶[SSet.{u + 2}] yq.1) ⊗
          (yq.1 ⟶[SSet.{u + 2}] zr.1))).obj d)
      exact hc
    change ((stageKanFunctor (C := C) zr.1).map (φ₁ ≫ φ₂)).hom.app d
        ((uncurry (Fp.map xp.1 zr.1)).app d (h, (eComp SSet.{u + 2} xp.1 yq.1 zr.1).app d (g₁, g₂))) =
      ((stageKanFunctor (C := C) zr.1).map φ₂).hom.app d
        ((uncurry (Fq.map yq.1 zr.1)).app d
          (((stageKanFunctor (C := C) yq.1).map φ₁).hom.app d
            ((uncurry (Fp.map xp.1 yq.1)).app d (h, g₁)), g₂))
    rw [hCompP, hL]
    exact congrArg (((stageKanFunctor (C := C) zr.1).map φ₂).hom.app d) hComm'

/-- Curried filtered cocone `simplicialRightCone (U3 (nerve (StageIdx C))) ⟶ Fun(U3 (N rexOpSimplicial), 𝒮)`
representing `rexCoreEnrichedFunctor C` as the filtered colimit of `rexCoreEnrichedFunctor M_S`. -/
private def rexStageCurriedCocone :
    simplicialRightCone (U3.obj (nerve (StageIdx C))) ⟶
      (ihom (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u}))).obj spaces.{u + 2} :=
  curry (
    (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u}) ◁
      ((liftedOrdinaryRightConeIso (StageIdx C)).inv ≫
        U3.map (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C))))) ≫
    Functor.LaxMonoidal.μ U3 _ _ ≫
    U3.map (coherentNerveProductIso rexOpSimplicial.{u}
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom ≫
    liftedSimplicialNerveMap (rexStageProductEnriched (C := C)))

private theorem uncurry_rexStageCurriedCocone_app (d : SimplexCategoryᵒᵖ)
    (s : (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u})).obj d)
    (t : (simplicialRightCone (U3.obj (nerve (StageIdx C)))).obj d) :
    (uncurry (rexStageCurriedCocone (C := C))).app d (s, t) =
      ((coherentNerveProductIso rexOpSimplicial.{u}
        (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom.app d
        (s.down, ((U3.map (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C)))).app d
          ((liftedOrdinaryRightConeIso (StageIdx C)).inv.app d t)).down)).comp
        SSet.{u + 2} (rexStageProductEnriched (C := C)) := by
  dsimp only [rexStageCurriedCocone]
  rw [uncurry_curry]
  change (liftedSimplicialNerveMap (rexStageProductEnriched (C := C))).app d
      ((U3.map (coherentNerveProductIso _ _).hom).app d
        ((Functor.LaxMonoidal.μ U3 _ _).app d
          (s, (U3.map (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C)))).app d
            ((liftedOrdinaryRightConeIso (StageIdx C)).inv.app d t)))) = _
  rcases s with ⟨s'⟩
  generalize ((U3.map (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C)))).app d
    ((liftedOrdinaryRightConeIso (StageIdx C)).inv.app d t)) = w
  rcases w with ⟨w'⟩
  rw [ulift_μ_app]
  rfl

/-- Constant enriched functor `B ⟶ C` at an object `x : C`. -/
private def constEnrichedFunctor (B C : SmallSimplicialCategory.{u + 2}) (x : C) : B ⟶ C where
  obj _ := x
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u + 2} x
  map_id a := by
    rw [← Category.assoc]
    have h1 : eId SSet.{u + 2} (C := B) a ≫ CartesianMonoidalCategory.toUnit _ =
        𝟙 (𝟙_ SSet.{u + 2}) := Subsingleton.elim _ _
    rw [h1, Category.id_comp]
  map_comp a b c := by
    have h1 : eComp SSet.{u + 2} (C := B) a b c ≫ CartesianMonoidalCategory.toUnit _ =
        CartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
    have h2 : (CartesianMonoidalCategory.toUnit (a ⟶[SSet.{u + 2}] b) ⊗ₘ
          CartesianMonoidalCategory.toUnit (b ⟶[SSet.{u + 2}] c)) ≫
        (eId SSet.{u + 2} x ⊗ₘ eId SSet.{u + 2} x) ≫ eComp SSet.{u + 2} x x x =
        CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u + 2} x := by
      have hId : (eId SSet.{u + 2} x ⊗ₘ eId SSet.{u + 2} x) ≫ eComp SSet.{u + 2} x x x =
          (λ_ (𝟙_ SSet.{u + 2})).hom ≫ eId SSet.{u + 2} x := by
        have hId' : (eId SSet.{u + 2} x ▷ (x ⟶[SSet.{u + 2}] x)) ≫ eComp SSet.{u + 2} x x x =
            (λ_ _).hom := by
          rw [← cancel_epi (λ_ _).inv, e_id_comp, Iso.inv_hom_id]
        rw [tensorHom_def', Category.assoc, hId']
        exact leftUnitor_naturality _
      rw [hId, ← Category.assoc]
      congr 1
    rw [← Category.assoc, h1, ← tensorHom_comp_tensorHom_assoc, h2]

set_option backward.isDefEq.respectTransparency false in
private theorem const_coherentNerveVertex_eq {B : SmallSimplicialCategory.{u + 2}} (x : B)
    (d : SimplexCategoryᵒᵖ) :
    (SSet.const ((coherentNerveVertexEquiv B).symm x) :
        (Δ[d.unop.len] : SSet.{u + 2}) ⟶ simplicialNerveFunctor.obj B).app d
      (SSet.yonedaEquiv (𝟙 _)) = constEnrichedFunctor (cosimplicialThickening.obj d.unop) B x := by
  have h1 : (SSet.const ((coherentNerveVertexEquiv B).symm x) :
      (Δ[d.unop.len] : SSet.{u + 2}) ⟶ simplicialNerveFunctor.obj B) =
      (stdSimplex.isTerminalObj₀.from _) ≫
        SSet.yonedaEquiv.symm ((coherentNerveVertexEquiv B).symm x) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s; rfl
  have h2 : ((SSet.const ((coherentNerveVertexEquiv B).symm x) :
      (Δ[d.unop.len] : SSet.{u + 2}) ⟶ simplicialNerveFunctor.obj B).app d
      (SSet.yonedaEquiv (𝟙 _))) =
      cosimplicialThickening.map (SimplexCategory.const d.unop ⦋0⦌ 0) ≫
        ((coherentNerveVertexEquiv B).symm x) := by
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) (SSet.yonedaEquiv (𝟙 _))
    refine hApp.trans ?_
    change ((simplicialNerveFunctor.obj B).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((coherentNerveVertexEquiv B).symm x)) = _
    rfl
  rw [h2]
  have hZero : ∀ z : Fin (⦋0⦌.len + 1), z = 0 := fun z ↦ by
    apply Fin.ext
    have hlt : z.val < 1 := by simpa only [SimplexCategory.len_mk] using z.isLt
    change z.val = (0 : Fin (⦋0⦌.len + 1)).val
    have h0 : (0 : Fin (⦋0⦌.len + 1)).val = 0 := by simp [SimplexCategory.len_mk]
    omega
  have hOrdAll : ∀ i : cosimplicialThickening.obj d.unop,
      (cosimplicialThickening.map (SimplexCategory.const d.unop ⦋0⦌ 0)).obj i =
        SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))) := fun i ↦ by
    apply congrArg SimplicialThickening.mk; apply ULift.ext; exact hZero _
  have hV0 : ((coherentNerveVertexEquiv B).symm x).obj
      (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1)))) = x := by
    have hNat := coherentNerveVertexEquiv_naturality ((coherentNerveVertexEquiv B).symm x)
      (𝟙 (cosimplicialThickening.obj ⦋0⦌))
    have hId0 : (simplicialNerveFunctor.map ((coherentNerveVertexEquiv B).symm x)).app (op ⦋0⦌)
        (𝟙 (cosimplicialThickening.obj ⦋0⦌)) = (coherentNerveVertexEquiv B).symm x := by
      change 𝟙 (cosimplicialThickening.obj ⦋0⦌) ≫ (coherentNerveVertexEquiv B).symm x = _
      exact Category.id_comp _
    rw [hId0, Equiv.apply_symm_apply] at hNat
    have hPt : SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))) =
        coherentNerveVertexEquiv (cosimplicialThickening.obj ⦋0⦌)
          (𝟙 (cosimplicialThickening.obj ⦋0⦌)) := by
      cases coherentNerveVertexEquiv (cosimplicialThickening.obj ⦋0⦌)
          (𝟙 (cosimplicialThickening.obj ⦋0⦌)) with
      | mk u =>
        cases u with
        | up a => exact congrArg (fun t ↦ SimplicialThickening.mk (ULift.up t)) (hZero a).symm
    rw [hPt]
    exact hNat.symm
  have hObj : ∀ i, (cosimplicialThickening.map (SimplexCategory.const d.unop ⦋0⦌ 0) ≫
      (coherentNerveVertexEquiv B).symm x).obj i = x := fun i ↦ by
    change ((coherentNerveVertexEquiv B).symm x).obj
      ((cosimplicialThickening.map (SimplexCategory.const d.unop ⦋0⦌ 0)).obj i) = x
    rw [hOrdAll i, hV0]
  have hMapAll : ∀ (a b : cosimplicialThickening.obj ⦋0⦌)
      (pf : (((coherentNerveVertexEquiv B).symm x).obj a ⟶[SSet.{u + 2}]
        ((coherentNerveVertexEquiv B).symm x).obj b) = (x ⟶[SSet.{u + 2}] x)),
      ((coherentNerveVertexEquiv B).symm x).map a b ≫ eqToHom pf =
        CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u + 2} x := by
    intro a b pf
    have ha : a = SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))) := by
      cases a with | mk a => cases a with | up a => exact congrArg (fun t ↦ SimplicialThickening.mk (ULift.up t)) (hZero a)
    have hb : b = SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))) := by
      cases b with | mk b => cases b with | up b => exact congrArg (fun t ↦ SimplicialThickening.mk (ULift.up t)) (hZero b)
    subst ha; subst hb
    have hId := ((coherentNerveVertexEquiv B).symm x).map_id
      (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))))
    have hIso : IsIso (eId SSet.{u + 2}
        (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))))) := by
      have hSub : ∀ n, Subsingleton (((SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))) :
          cosimplicialThickening.obj ⦋0⦌) ⟶[SSet.{u + 2}]
          SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1)))).obj n) := fun n ↦
        ⟨fun p q ↦ by
          apply nerve.ext_of_isThin (C := SimplicialThickening.Path
            (ULift.up (0 : Fin (⦋0⦌.len + 1))) (ULift.up (0 : Fin (⦋0⦌.len + 1)))) (n := n)
          funext k
          apply SimplicialThickening.Path.ext
          ext ⟨z⟩
          have hz := hZero z
          subst hz
          exact ⟨fun _ ↦ (q.obj k).left, fun _ ↦ (p.obj k).left⟩⟩
      apply (NatTrans.isIso_iff_isIso_app _).2; intro n
      rw [isIso_iff_bijective]
      exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _,
        fun y ↦ ⟨(PUnit.unit : (𝟙_ SSet.{u + 2}).obj n), Subsingleton.elim _ _⟩⟩
    have hMap0 : ((coherentNerveVertexEquiv B).symm x).map
        (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))))
        (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1)))) =
        CartesianMonoidalCategory.toUnit _ ≫
          eId SSet.{u + 2} (((coherentNerveVertexEquiv B).symm x).obj
            (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1))))) := by
      rw [← cancel_epi (eId SSet.{u + 2} (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1)))))]
      rw [hId, ← Category.assoc]
      have hUnit : eId SSet.{u + 2} (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1)))) ≫
          CartesianMonoidalCategory.toUnit _ = 𝟙 _ := Subsingleton.elim _ _
      rw [hUnit, Category.id_comp]
    rw [hMap0, Category.assoc]
    congr 1
    revert pf
    generalize ((coherentNerveVertexEquiv B).symm x).obj
      (SimplicialThickening.mk (ULift.up (0 : Fin (⦋0⦌.len + 1)))) = u at hV0 ⊢
    subst hV0
    intro pf
    simp only [eqToHom_refl, Category.comp_id]
  refine EnrichedFunctor.ext SSet.{u + 2} hObj fun i j ↦ ?_
  change ((cosimplicialThickening.map (SimplexCategory.const d.unop ⦋0⦌ 0)).map i j ≫
      ((coherentNerveVertexEquiv B).symm x).map _ _) ≫ eqToHom _ =
    CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u + 2} x
  rw [Category.assoc, hMapAll, ← Category.assoc]
  congr 1

private theorem admitsFiniteColimits_ulift' {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A) :
    letI : (U1.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
    AdmitsFiniteColimits (U1.obj A) := by
  let : (U1.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  intro K hK d
  obtain ⟨F, ⟨eF⟩⟩ := exists_iso_ulift_finSSet K
  let K₀ : SSet.{u} := SSet.uliftFunctor.{u, 0}.obj F.1.toSSet
  let eU : SSet.uliftFunctor.{u + 1, 0}.obj F.1.toSSet ≅ U1.obj K₀ :=
    NatIso.ofComponents
      (fun _ ↦
        { hom := TypeCat.ofHom fun x ↦ ⟨⟨x.down⟩⟩
          inv := TypeCat.ofHom fun x ↦ ⟨x.down.down⟩
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ ↦ rfl)
  let eK : K ≅ U1.obj K₀ := eF ≪≫ eU
  let d₀ : K₀ ⟶ A := fullyFaithfulSSetULift.{u, u + 1}.preimage (eK.inv ≫ d)
  have hd₀ : U1.map d₀ = eK.inv ≫ d := fullyFaithfulSSetULift.{u, u + 1}.map_preimage _
  have hFinK₀ : K₀.Finite := by
    have : F.1.toSSet.Finite := F.2
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u, 0}]
    exact (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{0, u, 0} F.1.toSSet
      Cardinal.aleph0).2 ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{0, 0} F.1.toSSet).2
        inferInstance)
  obtain ⟨c₀, hc₀Base, hc₀Colim⟩ := hA K₀ d₀
  let c : simplicialRightCone K ⟶ U1.obj A :=
    simplicialRightConeFunctor.map eK.hom ≫ (uliftRightConeIso.{u, u + 1} K₀).inv ≫ U1.map c₀
  refine ⟨c, ?_, ?_⟩
  · have hNat : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConeFunctor.map eK.hom =
        eK.hom ≫ simplicialJoinInl (U1.obj K₀) (Δ[0] : SSet.{u + 1}) :=
      simplicialJoinInl_naturality eK.hom (𝟙 (Δ[0] : SSet.{u + 1}))
    rw [show simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ c =
        (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConeFunctor.map eK.hom) ≫
          (uliftRightConeIso.{u, u + 1} K₀).inv ≫ U1.map c₀ from rfl, hNat]
    change eK.hom ≫ (simplicialRightConeDiagram.app (U1.obj K₀) ≫
        (uliftRightConeIso.{u, u + 1} K₀).inv) ≫ U1.map c₀ = d
    rw [uliftRightConeIso_diagram K₀]
    change eK.hom ≫ U1.map (simplicialJoinInl K₀ (Δ[0] : SSet.{u})) ≫ U1.map c₀ = d
    rw [← U1.map_comp, hc₀Base, hd₀, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · exact (isColimitDiagram_iff_of_iso eK
      ((uliftRightConeIso.{u, u + 1} K₀).inv ≫ U1.map c₀)).1
      ((isColimitDiagram_ulift_iff.{u, u + 1} c₀).2 hc₀Colim)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rexStageCurriedCocone_evalAtVertex_isColimit
    (hLocal : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hCol : AdmitsFiniteColimits C) (X : rexOpSimplicial.{u}) :
    let v : (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u})) _⦋0⦌ :=
      ULift.up ((coherentNerveVertexEquiv rexOpSimplicial.{u}).symm X)
    IsColimitDiagram (rexStageCurriedCocone (C := C) ≫ evalAtVertex v spaces.{u + 2}) := by
  intro v
  let A := X.unop.down
  let : A.1.1.Quasicategory := A.1.2
  let : (U1.obj A.1.1).Quasicategory := (quasicategory_ulift_iff _).2 A.1.2
  let hUA : AdmitsFiniteColimits (U1.obj A.1.1) :=
    admitsFiniteColimits_ulift' A.2
  let F : StageIdx C ⥤ SSet.{u + 2} :=
    { obj := fun S ↦ ((stageKanFunctor (C := C) X).obj (CategoryTheory.Join.left S)).obj
      map := fun f ↦ ((stageKanFunctor (C := C) X).map ((CategoryTheory.Join.inclLeft _ _).map f)).hom
      map_id := fun S ↦ by
        change ((stageKanFunctor (C := C) X).map (𝟙 (CategoryTheory.Join.left S))).hom = 𝟙 _
        exact congrArg (fun k ↦ k.hom) ((stageKanFunctor (C := C) X).map_id _)
      map_comp := fun f g ↦ by
        change ((stageKanFunctor (C := C) X).map
          ((CategoryTheory.Join.inclLeft _ _).map f ≫ (CategoryTheory.Join.inclLeft _ _).map g)).hom = _
        exact congrArg (fun k ↦ k.hom) ((stageKanFunctor (C := C) X).map_comp _ _) }
  let c : Cocone F :=
    { pt := ((stageKanFunctor (C := C) X).obj (OrdinaryRightCone.apex (StageIdx C))).obj
      ι :=
        { app := fun S ↦ ((stageKanFunctor (C := C) X).map
            ((OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (CategoryTheory.Join.left S))).hom
          naturality := fun S₁ S₂ f ↦ by
            dsimp only [F, Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            change ((stageKanFunctor (C := C) X).map ((CategoryTheory.Join.inclLeft _ _).map f)).hom ≫
              ((stageKanFunctor (C := C) X).map
                ((OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (CategoryTheory.Join.left S₂))).hom = _
            have hEq : (CategoryTheory.Join.inclLeft _ _).map f ≫
                (OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (CategoryTheory.Join.left S₂) =
                (OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (CategoryTheory.Join.left S₁) :=
              (OrdinaryRightCone.apexIsTerminal (StageIdx C)).hom_ext _ _
            rw [← hEq]
            exact (congrArg (fun k ↦ k.hom) ((stageKanFunctor (C := C) X).map_comp _ _)).symm } }
  have hEqCone : rexStageCurriedCocone (C := C) ≫ evalAtVertex v spaces.{u + 2} =
      strictKanCoconeNerve c
        (fun S ↦ ((stageKanFunctor (C := C) X).obj (CategoryTheory.Join.left S)).property)
        ((stageKanFunctor (C := C) X).obj (OrdinaryRightCone.apex (StageIdx C))).property := by
    rw [strictKanCoconeNerve, ← strictKanDiagramEnriched_nerve, comp_evalAtVertex]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    let w := (U3.map (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C)))).app d
      ((liftedOrdinaryRightConeIso (StageIdx C)).inv.app d s)
    let x0 : (simplicialNerveFunctor.obj rexOpSimplicial.{u}).obj d :=
      ((SSet.const v : simplicialRightCone (U3.obj (nerve (StageIdx C))) ⟶
        U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u})).app d s).down
    let u0 := ((coherentNerveProductIso rexOpSimplicial.{u}
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom.app d
      (x0, w.down))
    have hPair : u0 = SimplicialCategoryProduct.pair
        (constEnrichedFunctor (cosimplicialThickening.obj d.unop) rexOpSimplicial.{u} X) w.down := by
      apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
      · have hπ1 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (coherentNerveProductIso_π₁ rexOpSimplicial.{u}
            (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))) d)
          ((x0, w.down) : (simplicialNerveFunctor.obj rexOpSimplicial.{u} ⊗
            simplicialNerveFunctor.obj
              (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d)
        have hConst : x0 =
            constEnrichedFunctor (cosimplicialThickening.obj d.unop) rexOpSimplicial.{u} X := by
          have hFac : (SSet.yonedaEquiv.symm s ≫
              (SSet.const v : simplicialRightCone (U3.obj (nerve (StageIdx C))) ⟶
                U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u}))) =
              SSet.const v := SSet.comp_const _ _
          have hApp := congrArg ULift.down
            (ConcreteCategory.congr_hom (NatTrans.congr_app hFac d) (SSet.yonedaEquiv (𝟙 _)))
          have hSelf : (SSet.yonedaEquiv.symm s).app d (SSet.yonedaEquiv (𝟙 _)) = s :=
            Equiv.apply_symm_apply SSet.yonedaEquiv s
          change (((SSet.const v : _ ⟶ _).app d ((SSet.yonedaEquiv.symm s).app d
            (SSet.yonedaEquiv (𝟙 _)))).down) = _ at hApp
          rw [hSelf] at hApp
          exact hApp.trans (const_coherentNerveVertex_eq X d)
        change u0 ≫ SimplicialCategoryProduct.π₁ _ _ =
          SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₁ _ _
        rw [SimplicialCategoryProduct.pair_π₁, ← hConst]
        exact hπ1
      · have hπ2 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (coherentNerveProductIso_π₂ rexOpSimplicial.{u}
            (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))) d)
          ((x0, w.down) : (simplicialNerveFunctor.obj rexOpSimplicial.{u} ⊗
            simplicialNerveFunctor.obj
              (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d)
        change u0 ≫ SimplicialCategoryProduct.π₂ _ _ =
          SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₂ _ _
        rw [SimplicialCategoryProduct.pair_π₂]
        exact hπ2
    have hEqU : u0.comp SSet.{u + 2} (rexStageProductEnriched (C := C)) =
        w.down.comp SSet.{u + 2} (strictKanDiagramEnriched (coconeExtendToRightCone c)
          (coconeExtendToRightCone_kanComplex c
            (fun S ↦ ((stageKanFunctor (C := C) X).obj (Join.left S)).property)
            ((stageKanFunctor (C := C) X).obj (OrdinaryRightCone.apex (StageIdx C))).property)) := by
      have hStep1 : u0.comp SSet.{u + 2} (rexStageProductEnriched (C := C)) =
          w.down.comp SSet.{u + 2} (ordinaryFunctorEnriched (stageKanFunctor (C := C) X)) := by
        rw [hPair]
        refine EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) (fun i j ↦ ?_)
        let : (stageObj (w.down.obj i)).Quasicategory := stageObj_quasicategory (w.down.obj i)
        simp only [eqToHom_refl, Category.comp_id]
        apply uncurry_injective
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩
        let φ : (show OrdinaryRightCone (StageIdx C) from w.down.obj i) ⟶
            (show OrdinaryRightCone (StageIdx C) from w.down.obj j) := (w.down.map i j).app n p
        have hIdAction : (uncurry ((rexCoreEnrichedFunctor (stageObj (w.down.obj i))).map X X)).app n
            (h, (eId SSet.{u + 2} X).app n PUnit.unit) = h := by
          have hU := congrArg uncurry ((rexCoreEnrichedFunctor (stageObj (w.down.obj i))).map_id X)
          rw [uncurry_natural_left] at hU
          have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hU n)
            ((h, PUnit.unit) :
              (((rexCoreEnrichedFunctor (stageObj (w.down.obj i))).obj X).obj ⊗ 𝟙_ SSet.{u + 2}).obj n)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_whiskerLeft_app] at hApp
          refine hApp.trans ?_
          have hR : uncurry (eId SSet.{u + 2} ((rexCoreEnrichedFunctor (stageObj (w.down.obj i))).obj X)) =
              (ρ_ _).hom := by
            change uncurry (curry (ρ_ _).hom) = _; exact uncurry_curry _
          rw [hR]
          exact sset_rightUnitor_app n (h, PUnit.unit)
        change ((stageKanFunctor (C := C) X).map φ).hom.app n
            ((uncurry ((rexCoreEnrichedFunctor (stageObj (w.down.obj i))).map X X)).app n
              (h, (eId SSet.{u + 2} X).app n PUnit.unit)) =
          ((stageKanFunctor (C := C) X).map φ).hom.app n h
        rw [hIdAction]
      have hStep2 : ordinaryFunctorEnriched (stageKanFunctor (C := C) X) =
          strictKanDiagramEnriched (coconeExtendToRightCone c)
            (coconeExtendToRightCone_kanComplex c
              (fun S ↦ ((stageKanFunctor (C := C) X).obj (Join.left S)).property)
              ((stageKanFunctor (C := C) X).obj (OrdinaryRightCone.apex (StageIdx C))).property) := by
        refine EnrichedFunctor.ext SSet.{u + 2} (fun q ↦ ?_) (fun q₁ q₂ ↦ ?_)
        · cases q <;> rfl
        · rcases q₁ with S₁ | u₁ <;> rcases q₂ with S₂ | u₂
          · simp only [eqToHom_refl, Category.comp_id]
            apply uncurry_injective
            apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩; rfl
          · simp only [eqToHom_refl, Category.comp_id]
            apply uncurry_injective
            apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩
            let p' : (Join.left S₁ : OrdinaryRightCone (StageIdx C)) ⟶ Join.right u₂ := p
            have hu : u₂ = ULift.up 0 := Subsingleton.elim _ _
            subst hu
            have hp : p' = (OrdinaryRightCone.apexIsTerminal (StageIdx C)).from (Join.left S₁) :=
              Subsingleton.elim _ _
            change ((stageKanFunctor (C := C) X).map p').hom.app n h =
              ((coconeExtendToRightCone c).map p').app n h
            rw [hp]; rfl
          · apply uncurry_injective
            apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩
            exact PEmpty.elim p
          · simp only [eqToHom_refl, Category.comp_id]
            apply uncurry_injective
            apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩
            have hu1 : u₁ = ULift.up 0 := Subsingleton.elim _ _
            have hu2 : u₂ = ULift.up 0 := Subsingleton.elim _ _
            subst hu1 hu2
            let p' : OrdinaryRightCone.apex (StageIdx C) ⟶ OrdinaryRightCone.apex (StageIdx C) := p
            have hp : p' = 𝟙 _ := (OrdinaryRightCone.apexIsTerminal (StageIdx C)).hom_ext _ _
            change ((stageKanFunctor (C := C) X).map p').hom.app n h =
              ((coconeExtendToRightCone c).map p').app n h
            rw [hp]
            have hId1 : ((stageKanFunctor (C := C) X).map
                (𝟙 (OrdinaryRightCone.apex (StageIdx C)))).hom = 𝟙 _ :=
              congrArg (fun k ↦ k.hom)
                ((stageKanFunctor (C := C) X).map_id (OrdinaryRightCone.apex (StageIdx C)))
            have hId2 : (coconeExtendToRightCone c).map
                (𝟙 (OrdinaryRightCone.apex (StageIdx C))) = 𝟙 _ :=
              (coconeExtendToRightCone c).map_id _
            rw [hId1, hId2]; rfl
      rw [hStep1, hStep2]
    change (uncurry (rexStageCurriedCocone (C := C))).app d ((SSet.const v).app d s, s) = _
    rw [uncurry_rexStageCurriedCocone_app]
    exact hEqU
  rw [hEqCone]
  let : CategoryTheory.IsFiltered (StageIdx C) :=
    { nonempty := by
        obtain ⟨S, _⟩ := exists_closedSmallRexSubcat_superset hLocal hCol ∅ inferInstance
        exact ⟨ULift.up S⟩
      cocone_objs := fun S₁ S₂ ↦ by
        have : Small.{u} S₁.down.1 := S₁.down.2.1
        have : Small.{u} S₂.down.1 := S₂.down.2.1
        obtain ⟨S₃, hS₃⟩ := exists_closedSmallRexSubcat_superset hLocal hCol
          (S₁.down.1 ∪ S₂.down.1) (small_union S₁.down.1 S₂.down.1)
        exact ⟨ULift.up S₃, homOfLE (Set.subset_union_left.trans hS₃),
          homOfLE (Set.subset_union_right.trans hS₃), trivial⟩
      cocone_maps := fun _ S _ _ ↦ ⟨S, 𝟙 S, Subsingleton.elim _ _⟩ }
  refine isColimitDiagram_strictKanCoconeNerve_of_geometric c _ _ ?_
  let Amb := U2.obj (rexFunctorCore (U1.obj A.1.1) C)
  let stageSub : StageIdx C → Amb.Subcomplex := fun S ↦
    Subcomplex.range (c.ι.app S)
  have hMonoApp : ∀ S : StageIdx C, Mono (c.ι.app S) := fun S ↦ by
    let : (subcatOfSet C S.down.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have hEq := rexPostcomp_ι (U1.obj A.1.1) (subcatOfSet C S.down.1).ι
      (isRightExact_closedSubcat_ι S.down)
    have : Mono ((ihom (U1.obj A.1.1)).map (subcatOfSet C S.down.1).ι) := inferInstance
    have : Mono ((rexFunctors (U1.obj A.1.1) (subcatOfSet C S.down.1 : SSet.{u + 1})).ι ≫
        (ihom (U1.obj A.1.1)).map (subcatOfSet C S.down.1).ι) := mono_comp _ _
    have hM1 : Mono (rexPostcomp (U1.obj A.1.1) (subcatOfSet C S.down.1).ι
        (isRightExact_closedSubcat_ι S.down)) := by
      have hComp : Mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) (subcatOfSet C S.down.1 : SSet.{u + 1}) :
          SSet.{u + 1})).ι ≫ (rexFunctors (U1.obj A.1.1) (subcatOfSet C S.down.1 : SSet.{u + 1})).ι ≫
          (ihom (U1.obj A.1.1)).map (subcatOfSet C S.down.1).ι) :=
        mono_comp _ _
      rw [← hEq] at hComp
      exact mono_of_mono _ ((equivalenceCore _).ι ≫ (rexFunctors _ _).ι)
    exact U2.map_mono (rexPostcomp (U1.obj A.1.1) (subcatOfSet C S.down.1).ι
      (isRightExact_closedSubcat_ι S.down))
  have hStageMono : Monotone stageSub := by
    intro S₁ S₂ hle
    have hFac : c.ι.app S₁ = F.map (homOfLE hle) ≫ c.ι.app S₂ := (c.w (homOfLE hle)).symm
    dsimp only [stageSub]
    rw [hFac]
    rintro n _ ⟨y, rfl⟩
    exact ⟨(F.map (homOfLE hle)).app n y, rfl⟩
  have hUnionTop : (⨆ S : StageIdx C, stageSub S) = ⊤ := by
    apply top_unique
    intro n x _
    rcases x with ⟨x⟩
    let σ : U1.obj A.1.1 ⊗ (Δ[n.unop.len] : SSet.{u + 1}) ⟶ C :=
      uncurry (SSet.yonedaEquiv.symm x.val.val)
    let V : Set (C _⦋0⦌) := Set.range (σ.app (op ⦋0⦌))
    have hSmallDom : Small.{u} ((U1.obj A.1.1 ⊗ (Δ[n.unop.len] : SSet.{u + 1})) _⦋0⦌) := by
      have : Small.{u} ((U1.obj A.1.1) _⦋0⦌) :=
        small_of_injective (f := ULift.down (α := A.1.1 _⦋0⦌)) ULift.down_injective
      have : Small.{u} ((Δ[n.unop.len] : SSet.{u + 1}) _⦋0⦌) :=
        small_of_injective (f := SSet.stdSimplex.obj₀Equiv (n := n.unop.len))
          (SSet.stdSimplex.obj₀Equiv).injective
      exact small_prod
    have hSmallV : Small.{u} V := small_range _
    obtain ⟨S, hVS⟩ := exists_closedSmallRexSubcat_superset hLocal hCol V hSmallV
    have hσSub : Subcomplex.range σ ≤ subcatOfSet C S.1 := by
      refine range_le_fullSubcategory_of_vertices _ _ fun p ↦ hVS ⟨p, rfl⟩
    let : (subcatOfSet C S.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let : ((ihom (U1.obj A.1.1)).obj C).Quasicategory := quasicategory_ihom _ _
    let : (rexFunctors (U1.obj A.1.1) C : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let : ((ihom (U1.obj A.1.1)).obj (subcatOfSet C S.1 : SSet.{u + 1})).Quasicategory :=
      quasicategory_ihom _ _
    let : (rexFunctors (U1.obj A.1.1) (subcatOfSet C S.1 : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let z : ((ihom (U1.obj A.1.1)).obj (subcatOfSet C S.1 : SSet.{u + 1})).obj n :=
      SSet.yonedaEquiv (curry (Subcomplex.lift σ hσSub))
    have hzEq : ((ihom (U1.obj A.1.1)).map (subcatOfSet C S.1).ι).app n z = x.val.val := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
    have hzRex : z ∈ (rexFunctors (U1.obj A.1.1) (subcatOfSet C S.1 : SSet.{u + 1})).obj n := by
      intro i
      let Φ := (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) (subcatOfSet C S.1 : SSet.{u + 1})).symm
        (((ihom (U1.obj A.1.1)).obj (subcatOfSet C S.1 : SSet.{u + 1})).map i.op z)
      have hΦComp : Φ ≫ (subcatOfSet C S.1).ι =
          (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) C).symm (((ihom (U1.obj A.1.1)).obj C).map i.op x.val.val) := by
        apply (SSet.functionSpaceVertexEquiv (U1.obj A.1.1) C).injective
        rw [Equiv.apply_symm_apply, ← ihom_map_functionSpaceVertexEquiv (subcatOfSet C S.1).ι Φ,
          Equiv.apply_symm_apply, ← hzEq]
        exact (natTrans_naturality_app ((ihom (U1.obj A.1.1)).map (subcatOfSet C S.1).ι) i.op z).symm
      have hRexC : IsRightExact (Φ ≫ (subcatOfSet C S.1).ι) := by
        rw [hΦComp]; exact x.val.property i
      exact (isRightExact_iff_comp_closedSubcat_ι S hUA Φ).2 hRexC
    have hzCore : (⟨z, hzRex⟩ : (rexFunctors (U1.obj A.1.1) (subcatOfSet C S.1 : SSet.{u + 1}) :
        SSet.{u + 1}).obj n) ∈
        (equivalenceCore (rexFunctors (U1.obj A.1.1) (subcatOfSet C S.1 : SSet.{u + 1}) :
          SSet.{u + 1})).obj n := by
      intro e
      have hIsoX : IsIso (homMk (Edge.mk' ((rexFunctors (U1.obj A.1.1) C : SSet.{u + 1}).map e.op x.val))) :=
        (isIso_homMk_iff_nonempty_invStruct _).2 (x.property e)
      have hIsoAmb : IsIso (homMk (Edge.mk' (((ihom (U1.obj A.1.1)).obj C).map e.op x.val.val))) :=
        Functor.map_isIso (mapHomotopyCategory (rexFunctors (U1.obj A.1.1) C).ι)
          (homMk (Edge.mk' ((rexFunctors (U1.obj A.1.1) C : SSet.{u + 1}).map e.op x.val)))
      have hFF : SimplicialMap.IsFullyFaithful
          ((rexFunctors (U1.obj A.1.1) (subcatOfSet C S.1 : SSet.{u + 1})).ι ≫
            (ihom (U1.obj A.1.1)).map (subcatOfSet C S.1).ι) :=
        fullyFaithful_comp _ _ (isFullyFaithful_fullSubcategory_ι _)
          (isFullyFaithful_ihom_map (isFullyFaithful_fullSubcategory_ι _))
      refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
      apply isIso_homMk_of_fullyFaithful_map hFF
      have hEdge : (((rexFunctors _ _).ι ≫ (ihom (U1.obj A.1.1)).map (subcatOfSet C S.1).ι).app (op ⦋1⦌)
          ((rexFunctors _ _ : SSet.{u + 1}).map e.op ⟨z, hzRex⟩)) =
          ((ihom (U1.obj A.1.1)).obj C).map e.op x.val.val := by
        rw [← hzEq]
        exact (natTrans_naturality_app ((ihom (U1.obj A.1.1)).map (subcatOfSet C S.1).ι) e.op z).symm
      rw [hEdge]; exact hIsoAmb
    have hMem : ULift.up x ∈ (stageSub (ULift.up S)).obj n := by
      refine ⟨ULift.up ⟨⟨z, hzRex⟩, hzCore⟩, ?_⟩
      apply ULift.ext; apply Subtype.ext; apply Subtype.ext
      have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app
        (rexPostcomp_ι (U1.obj A.1.1) (subcatOfSet C S.1).ι (isRightExact_closedSubcat_ι S)) n)
        ⟨⟨z, hzRex⟩, hzCore⟩
      exact hComp.trans hzEq
    exact le_iSup stageSub (ULift.up S) n hMem
  let eDiag : F ≅ subcomplexUnionDiagram hStageMono :=
    NatIso.ofComponents (fun S ↦ asIso (Subcomplex.toRange (c.ι.app S))) fun {S₁ S₂} f ↦ by
      apply (cancel_mono (stageSub S₂).ι).1
      rw [Category.assoc, Category.assoc]
      dsimp only [asIso_hom]
      have hL : Subcomplex.toRange (c.ι.app S₂) ≫ (stageSub S₂).ι = c.ι.app S₂ :=
        Subcomplex.toRange_ι (c.ι.app S₂)
      have hR1 : (subcomplexUnionDiagram hStageMono).map f ≫ (stageSub S₂).ι = (stageSub S₁).ι := by
        change Subcomplex.homOfLE (hStageMono (leOfHom f)) ≫ (stageSub S₂).ι = (stageSub S₁).ι
        exact Subcomplex.homOfLE_ι _
      have hR2 : Subcomplex.toRange (c.ι.app S₁) ≫ (stageSub S₁).ι = c.ι.app S₁ :=
        Subcomplex.toRange_ι (c.ι.app S₁)
      rw [hL, hR1, hR2]
      exact c.w f
  have hColimC : IsColimit c :=
    (IsColimit.precomposeHomEquiv eDiag.symm c).1
      (IsColimit.ofIsoColimit (isColimit_subcomplexUnionCocone hStageMono hUnionTop)
        (Cocone.ext (Iso.refl Amb) fun S ↦ by
          dsimp only [eDiag, subcomplexUnionCocone]
          rw [Iso.refl_hom, Category.comp_id]
          change (stageSub S).ι = (asIso (Subcomplex.toRange (c.ι.app S))).inv ≫ c.ι.app S
          rw [Iso.eq_inv_comp]
          exact (Subcomplex.toRange_ι (c.ι.app S)).symm))
  have hDescIso : Limits.colimit.desc F c =
      (IsColimit.coconePointUniqueUpToIso (colimit.isColimit F) hColimC).hom := by
    apply (colimit.isColimit F).hom_ext; intro S
    simp
  rw [hDescIso]
  exact MorphismProperty.of_isIso _ _

set_option backward.isDefEq.respectTransparency false in
private theorem rexStageCurriedCocone_stageVertex (S : StageIdx C) :
    let : (subcatOfSet C S.down.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    (SSet.functionSpaceVertexEquiv (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u}))
        spaces.{u + 2}).symm
      ((simplicialRightConeDiagram.app (U3.obj (nerve (StageIdx C))) ≫
          rexStageCurriedCocone (C := C)).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm S))) =
      liftedSimplicialNerveMap (rexCoreEnrichedFunctor (subcatOfSet C S.down.1 : SSet.{u + 1})) := by
  let : (subcatOfSet C S.down.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  apply (SSet.functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
  let sBase : (nerve (StageIdx C)).obj d :=
    ((SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm S)) :
      (Δ[0] : SSet.{u + 3}) ⟶ U3.obj (nerve (StageIdx C))).app d t).down
  have hBase := ConcreteCategory.congr_hom (NatTrans.congr_app
    (liftedOrdinaryRightConeIso_base (StageIdx C)) d)
    (ULift.up sBase : (U3.obj (nerve (StageIdx C))).obj d)
  have hInv : (liftedOrdinaryRightConeIso (StageIdx C)).inv.app d
      ((simplicialRightConeDiagram.app (U3.obj (nerve (StageIdx C)))).app d
        (ULift.up sBase)) =
      ULift.up ((nerveMap (OrdinaryRightCone.incl (StageIdx C))).app d sBase) := by
    have hEq := congrArg ((liftedOrdinaryRightConeIso (StageIdx C)).inv.app d) hBase
    refine hEq.symm.trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((liftedOrdinaryRightConeIso (StageIdx C)).hom_inv_id) d) _
  let w0 : (simplicialNerveFunctor.obj
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d :=
    (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C))).app d
      ((nerveMap (OrdinaryRightCone.incl (StageIdx C))).app d sBase)
  have hw0Obj : ∀ i, w0.obj i = Join.left S := fun i ↦ by
    change Join.left (sBase.obj i.as.down) = Join.left S
    rfl
  have hw0 : w0 = constEnrichedFunctor (cosimplicialThickening.obj d.unop)
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C)))) (Join.left S) := by
    refine EnrichedFunctor.ext SSet.{u + 2} hw0Obj fun i j ↦ ?_
    ext n : 2; ext p
    have hSub : Subsingleton ((Join.left S : OrdinaryRightCone (StageIdx C)) ⟶ Join.left S) :=
      ⟨fun a b ↦ by
        have ff := Join.inclLeftFullyFaithful (StageIdx C) (ULift.{u + 2} (Fin 1))
        rw [← ff.map_preimage a, ← ff.map_preimage b]
        congr 1; exact Subsingleton.elim _ _⟩
    exact hSub.elim _ _
  have hProd : (coherentNerveProductIso rexOpSimplicial.{u}
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom.app d
      (s.down, w0) =
      SimplicialCategoryProduct.pair s.down w0 := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · change _ ≫ SimplicialCategoryProduct.π₁ _ _ =
        SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₁ _ _
      rw [SimplicialCategoryProduct.pair_π₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentNerveProductIso_π₁ rexOpSimplicial.{u}
          (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))) d)
        ((s.down, w0) : (simplicialNerveFunctor.obj rexOpSimplicial.{u} ⊗
          simplicialNerveFunctor.obj
            (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d)
    · change _ ≫ SimplicialCategoryProduct.π₂ _ _ =
        SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₂ _ _
      rw [SimplicialCategoryProduct.pair_π₂]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentNerveProductIso_π₂ rexOpSimplicial.{u}
          (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))) d)
        ((s.down, w0) : (simplicialNerveFunctor.obj rexOpSimplicial.{u} ⊗
          simplicialNerveFunctor.obj
            (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d)
  have hYon : SSet.yonedaEquiv.symm ((simplicialRightConeDiagram.app (U3.obj (nerve (StageIdx C))) ≫
      rexStageCurriedCocone (C := C)).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm S))) =
      SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm S)) ≫
        simplicialRightConeDiagram.app (U3.obj (nerve (StageIdx C))) ≫
        rexStageCurriedCocone (C := C) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hYon, uncurry_natural_left]
  change (uncurry (rexStageCurriedCocone (C := C))).app d
      (s, (simplicialRightConeDiagram.app (U3.obj (nerve (StageIdx C)))).app d (ULift.up sBase)) =
    s.down.comp SSet.{u + 2} (rexCoreEnrichedFunctor (subcatOfSet C S.down.1 : SSet.{u + 1}))
  rw [uncurry_rexStageCurriedCocone_app, hInv]
  change ((coherentNerveProductIso rexOpSimplicial.{u}
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom.app d
      (s.down, w0)).comp SSet.{u + 2} (rexStageProductEnriched (C := C)) = _
  rw [hProd, hw0]
  refine EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) fun i j ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩
  change ((stageKanFunctor (C := C) (s.down.obj j)).map (𝟙 (Join.left S))).hom.app n
      ((uncurry ((rexCoreEnrichedFunctor (subcatOfSet C S.down.1 : SSet.{u + 1})).map
        (s.down.obj i) (s.down.obj j))).app n (h, (s.down.map i j).app n p)) = _
  have hIdS : ((stageKanFunctor (C := C) (s.down.obj j)).map (𝟙 (Join.left S))).hom = 𝟙 _ :=
    congrArg (fun k ↦ k.hom) ((stageKanFunctor (C := C) (s.down.obj j)).map_id (Join.left S))
  rw [hIdS]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rexStageCurriedCocone_apex :
    (SSet.functionSpaceVertexEquiv (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u}))
        spaces.{u + 2}).symm (colimitConeApex (rexStageCurriedCocone (C := C))) =
      liftedSimplicialNerveMap (rexCoreEnrichedFunctor C) := by
  apply (SSet.functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [uncurry_functionSpaceVertex]
  have hApexIso : simplicialRightConePoint.app (U3.obj (nerve (StageIdx C))) ≫
      (liftedOrdinaryRightConeIso (StageIdx C)).inv =
      SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex (StageIdx C)))) := by
    rw [Iso.comp_inv_eq]
    dsimp only [liftedOrdinaryRightConeIso]
    rw [Iso.trans_hom, ← Category.assoc]
    have hConst : (SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex (StageIdx C)))) :
        (Δ[0] : SSet.{u + 3}) ⟶ U3.obj (nerve (OrdinaryRightCone (StageIdx C)))) =
        (uliftStdIso.{u + 2, u + 3} ⦋0⦌).inv ≫
          U3.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex (StageIdx C)))) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl
    rw [hConst, Category.assoc]
    change simplicialRightConePoint.app (U3.obj (nerve (StageIdx C))) =
      (uliftStdIso.{u + 2, u + 3} ⦋0⦌).inv ≫
        (U3.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex (StageIdx C)))) ≫
          U3.map (OrdinaryRightCone.nerveIso (StageIdx C)).hom) ≫
        (uliftJoinStdIso.{u + 2, u + 3} (nerve (StageIdx C)) ⦋0⦌).hom
    rw [← U3.map_comp, OrdinaryRightCone.nerveIso_hom_apex]
    have hJoin : U3.map (simplicialRightConePoint.app (nerve (StageIdx C))) ≫
        (uliftJoinStdIso.{u + 2, u + 3} (nerve (StageIdx C)) ⦋0⦌).hom =
        (uliftStdIso.{u + 2, u + 3} ⦋0⦌).hom ≫
          simplicialRightConePoint.app (U3.obj (nerve (StageIdx C))) := by
      rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
      change (SSet.uliftFunctor.{u + 3, u + 2}.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve (StageIdx C)) (Δ[0] : SSet.{u + 2})) ≫
          (uliftJoinIso.{u + 2, u + 3} (nerve (StageIdx C)) (Δ[0] : SSet.{u + 2})).hom) ≫ _ = _
      rw [LeanFormalizations.Quasicategories.uliftJoinIso_inr]
      change LeanFormalizations.Quasicategories.simplicialJoinInr (U3.obj (nerve (StageIdx C)))
          (U3.obj (Δ[0] : SSet.{u + 2})) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (U3.obj (nerve (StageIdx C))) ×ₘ (uliftStdIso.{u + 2, u + 3} ⦋0⦌).hom) =
        (uliftStdIso.{u + 2, u + 3} ⦋0⦌).hom ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr (U3.obj (nerve (StageIdx C)))
            (Δ[0] : SSet.{u + 3})
      exact simplicialJoinInr_naturality (𝟙 (U3.obj (nerve (StageIdx C))))
        (uliftStdIso.{u + 2, u + 3} ⦋0⦌).hom
    rw [hJoin, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
  let sApex : (nerve (OrdinaryRightCone (StageIdx C))).obj d :=
    ((SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex (StageIdx C)))) :
      (Δ[0] : SSet.{u + 3}) ⟶ U3.obj (nerve (OrdinaryRightCone (StageIdx C)))).app d t).down
  let w0 : (simplicialNerveFunctor.obj
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d :=
    (nerveToDiscreteSimplicialNerve (OrdinaryRightCone (StageIdx C))).app d sApex
  have hw0Obj : ∀ i, w0.obj i = OrdinaryRightCone.apex (StageIdx C) := fun i ↦ rfl
  have hw0 : w0 = constEnrichedFunctor (cosimplicialThickening.obj d.unop)
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))
      (OrdinaryRightCone.apex (StageIdx C)) := by
    refine EnrichedFunctor.ext SSet.{u + 2} hw0Obj fun i j ↦ ?_
    ext n : 2; ext p
    change _ = (show OrdinaryRightCone.apex (StageIdx C) ⟶ OrdinaryRightCone.apex (StageIdx C) from 𝟙 _)
    exact (OrdinaryRightCone.apexIsTerminal (StageIdx C)).hom_ext _ _
  have hProd : (coherentNerveProductIso rexOpSimplicial.{u}
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom.app d
      (s.down, w0) =
      SimplicialCategoryProduct.pair s.down w0 := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · change _ ≫ SimplicialCategoryProduct.π₁ _ _ =
        SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₁ _ _
      rw [SimplicialCategoryProduct.pair_π₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentNerveProductIso_π₁ rexOpSimplicial.{u}
          (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))) d)
        ((s.down, w0) : (simplicialNerveFunctor.obj rexOpSimplicial.{u} ⊗
          simplicialNerveFunctor.obj
            (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d)
    · change _ ≫ SimplicialCategoryProduct.π₂ _ _ =
        SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₂ _ _
      rw [SimplicialCategoryProduct.pair_π₂]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentNerveProductIso_π₂ rexOpSimplicial.{u}
          (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))) d)
        ((s.down, w0) : (simplicialNerveFunctor.obj rexOpSimplicial.{u} ⊗
          simplicialNerveFunctor.obj
            (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).obj d)
  have hInvApex : (liftedOrdinaryRightConeIso (StageIdx C)).inv.app d
      ((simplicialRightConePoint.app (U3.obj (nerve (StageIdx C)))).app d t) =
      ULift.up sApex :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hApexIso d) t
  have hYon : (SSet.yonedaEquiv.symm (colimitConeApex (rexStageCurriedCocone (C := C)))) =
      simplicialRightConePoint.app (U3.obj (nerve (StageIdx C))) ≫ rexStageCurriedCocone (C := C) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  rw [hYon, uncurry_natural_left]
  change (uncurry (rexStageCurriedCocone (C := C))).app d
      (s, (simplicialRightConePoint.app (U3.obj (nerve (StageIdx C)))).app d t) =
    s.down.comp SSet.{u + 2} (rexCoreEnrichedFunctor C)
  rw [uncurry_rexStageCurriedCocone_app, hInvApex]
  change ((coherentNerveProductIso rexOpSimplicial.{u}
      (discreteSimplicialCategory (Cat.of (OrdinaryRightCone (StageIdx C))))).hom.app d
      (s.down, w0)).comp SSet.{u + 2} (rexStageProductEnriched (C := C)) = _
  rw [hProd, hw0]
  refine EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) fun i j ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨h, p⟩
  change ((stageKanFunctor (C := C) (s.down.obj j)).map (𝟙 (OrdinaryRightCone.apex (StageIdx C)))).hom.app n
      ((uncurry ((rexCoreEnrichedFunctor C).map (s.down.obj i) (s.down.obj j))).app n
        (h, (s.down.map i j).app n p)) = _
  have hIdA : ((stageKanFunctor (C := C) (s.down.obj j)).map
      (𝟙 (OrdinaryRightCone.apex (StageIdx C)))).hom = 𝟙 _ :=
    congrArg (fun k ↦ k.hom)
      ((stageKanFunctor (C := C) (s.down.obj j)).map_id (OrdinaryRightCone.apex (StageIdx C)))
  rw [hIdA]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isPullbackSquare_rexCoreEnrichedFunctor
    (hLocal : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hCol : AdmitsFiniteColimits C)
    (q₀ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj rexOpSimplicial.{u})
    (hq₀ : IsPullbackSquare q₀) :
    IsPullbackSquare (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
      liftedSimplicialNerveMap (rexCoreEnrichedFunctor C)) := by
  let : (U3.obj (simplicialNerveFunctor.obj rexOpSimplicial.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2
      (@SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rexOpSimplicial.{u}) _ _
        kanComplex_rexOpSimplicial_hom)
  let : FunctorToTypes.Small.{u + 2} (U3.obj (nerve (StageIdx C))) := fun n ↦
    small_of_injective (f := ULift.down (α := (nerve (StageIdx C)).obj n)) ULift.down_injective
  have hFilt : IsKappaFiltered (U3.obj (nerve (StageIdx C))) Cardinal.aleph0.{u + 2} :=
    isKappaFiltered_ulift_nerve_closedSmallRexSubcat hLocal hCol
  have hPB := hFilt.isPullbackSquare_comp_of_pointwise_colimitDiagram
    (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀)
    (rexStageCurriedCocone (C := C))
    (fun v ↦ by
      obtain ⟨v, rfl⟩ := ULift.up_surjective v
      obtain ⟨X, rfl⟩ := (coherentNerveVertexEquiv rexOpSimplicial.{u}).symm.surjective v
      exact rexStageCurriedCocone_evalAtVertex_isColimit hLocal hCol X)
    (fun k ↦ by
      obtain ⟨k, rfl⟩ := ULift.up_surjective k
      obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective k
      let : (subcatOfSet C S.down.1 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
      rw [rexStageCurriedCocone_stageVertex S]
      obtain ⟨A_S, e_S, he_S⟩ := exists_smallModel_closedSubcat hLocal S.down
      have hRep : IsPullbackSquare (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
          liftedSimplicialNerveMap (covariantHomLabel kanComplex_rexOpSimplicial_hom
            (op (ULift.up A_S)))) :=
        (isPullbackSquare_iff_forall_covariantHomLabel kanComplex_rexOpSimplicial_hom q₀).1 hq₀
          (op (ULift.up A_S))
      have hHom : AreHomotopic
          (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
            liftedSimplicialNerveMap (covariantHomLabel kanComplex_rexOpSimplicial_hom
              (op (ULift.up A_S))))
          (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
            liftedSimplicialNerveMap (rexCoreEnrichedFunctor (subcatOfSet C S.down.1 : SSet.{u + 1}))) := by
        have h1 := (areHomotopic_covariantHomLabel_rexCore A_S e_S he_S).comp_left
          (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀)
        simpa only [Category.assoc] using h1
      change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ _)
      exact (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left horn22LeftConeIsoSquare.hom)).1 hRep)
  rw [rexStageCurriedCocone_apex] at hPB
  simpa only [Category.assoc] using hPB

end FilteredPullback

set_option backward.isDefEq.respectTransparency false in
/-- `simplicialNerveFunctor.map covPresheafEnrichedFunctor` preserves pullback squares. -/
theorem isPullbackSquare_covPresheafEnrichedFunctor
    (q₀ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj rexOpSimplicial.{u})
    (hq₀ : IsPullbackSquare q₀) :
    IsPullbackSquare (q₀ ≫ simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u}) := by
  refine (isPullbackSquare_iff_forall_covariantHomLabel kanComplex_rTopSimplicial_hom
    (q₀ ≫ simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u})).2 fun P ↦ ?_
  let T : SSet.{u + 1} := P.1.1
  have hT : IsInfinityTopos.{u, u + 1} T := P.2
  have hPEq : P = RTopStrict.of hT := rfl
  rw [hPEq]
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hCorePB : IsPullbackSquare (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
      liftedSimplicialNerveMap (rexCoreEnrichedFunctor (corepTopos hT : SSet.{u + 1}))) :=
    isPullbackSquare_rexCoreEnrichedFunctor (isLocallySmall_corepTopos hT)
      (admitsFiniteColimits_corepTopos hT) q₀ hq₀
  have hHom : AreHomotopic
      (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
        liftedSimplicialNerveMap (covPresheafEnrichedFunctor.{u}.comp SSet.{u + 2}
          (covariantHomLabel kanComplex_rTopSimplicial_hom (RTopStrict.of hT))))
      (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
        liftedSimplicialNerveMap (rexCoreEnrichedFunctor (corepTopos hT : SSet.{u + 1}))) := by
    have h1 := (areHomotopic_covPresheaf_representable hT).comp_left
      (uliftSquareIso.{u + 2}.inv ≫ U3.map q₀)
    simpa only [Category.assoc] using h1
  have hComp : uliftSquareIso.{u + 2}.inv ≫
      U3.map (q₀ ≫ simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u}) ≫
      liftedSimplicialNerveMap (covariantHomLabel kanComplex_rTopSimplicial_hom (RTopStrict.of hT)) =
      uliftSquareIso.{u + 2}.inv ≫ U3.map q₀ ≫
        liftedSimplicialNerveMap (covPresheafEnrichedFunctor.{u}.comp SSet.{u + 2}
          (covariantHomLabel kanComplex_rTopSimplicial_hom (RTopStrict.of hT))) := by
    rw [U3.map_comp, Category.assoc (U3.map q₀), StrictDiagram.liftedSimplicialNerveMap_precomp]
  rw [hComp]
  exact (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left horn22LeftConeIsoSquare.hom)).2 hCorePB

/-! ### Section 5: Pullback preservation of `covPresheafNerveFunctor` and presheaf cospans -/

private def liftOppositeIso' (B : SmallSimplicialCategory.{u + 1}) :
    coherentYonedaLift (NativeCoherentOpposite.O B) ≅
      NativeCoherentOpposite.O (coherentYonedaLift B) where
  hom := liftOppositeIso B
  inv :=
    { obj := fun x ↦ ULift.up (Opposite.op x.unop.down)
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun x y z ↦ by
        change eComp SSet.{u + 2} (C := NativeCoherentOpposite.O (coherentYonedaLift B)) x y z ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u + 2} (C := coherentYonedaLift (NativeCoherentOpposite.O B))
            (ULift.up (Opposite.op x.unop.down)) (ULift.up (Opposite.op y.unop.down))
            (ULift.up (Opposite.op z.unop.down))
        rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        change (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫
            U2.map (eComp SSet.{u + 1} z.unop.down y.unop.down x.unop.down) =
          Functor.LaxMonoidal.μ U2 _ _ ≫
            U2.map ((β_ _ _).hom ≫ eComp SSet.{u + 1} z.unop.down y.unop.down x.unop.down)
        rw [U2.map_comp, ← Category.assoc, ← Category.assoc]
        exact (congrArg (· ≫ U2.map (eComp SSet.{u + 1} z.unop.down y.unop.down x.unop.down))
          (ulift_μ_braiding _ _)).symm }
  hom_inv_id := by
    refine EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    exact Category.comp_id _
  inv_hom_id := by
    refine EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- **Main theorem of this module:** `covPresheafNerveFunctor` sends every pushout square in
`catInfinityRex.{u}` to a pullback square in `rTop.{u}`. -/
theorem isPullbackSquare_covPresheafNerveFunctor
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (catInfinityRex.{u} : SSet.{u + 1}))
    (hσ : IsPushoutSquare σ) :
    IsPullbackSquare (uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫
      covPresheafNerveFunctor.{u}) := by
  let : (catInfinityRex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityRex
  have hPB1 : IsPullbackSquare (squareOpIso.inv ≫ opFunctor.map σ) :=
    (isPushoutSquare_iff_isPullbackSquare_opposite σ).1 hσ
  have hPB2 : IsPullbackSquare (uliftSquareIso.{u + 1}.inv ≫
      U2.map (squareOpIso.inv ≫ opFunctor.map σ)) := by
    change IsLimitDiagram (horn22LeftConeIsoSquare.{u + 2}.hom ≫ uliftSquareIso.{u + 1}.inv ≫
      U2.map (squareOpIso.inv ≫ opFunctor.map σ))
    have hC := uliftSquareIso_cone_compat.{u + 1}
    have hC' : (uliftLeftConeIso.{u + 1, u + 2} (horn 2 (2 : Fin 3) : SSet.{u + 1})).inv ≫
        U2.map horn22LeftConeIsoSquare.{u + 1}.hom =
        simplicialLeftConeFunctor.map uliftHorn22Iso.{u + 1}.hom ≫
          horn22LeftConeIsoSquare.{u + 2}.hom ≫ uliftSquareIso.{u + 1}.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
      exact hC.symm
    have hEq : (uliftLeftConeIso.{u + 1, u + 2} (horn 2 (2 : Fin 3) : SSet.{u + 1})).inv ≫
        U2.map (horn22LeftConeIsoSquare.{u + 1}.hom ≫ squareOpIso.inv ≫ opFunctor.map σ) =
        simplicialLeftConeFunctor.map uliftHorn22Iso.{u + 1}.hom ≫
        horn22LeftConeIsoSquare.{u + 2}.hom ≫ uliftSquareIso.{u + 1}.inv ≫
        U2.map (squareOpIso.inv ≫ opFunctor.map σ) := by
      rw [U2.map_comp, ← Category.assoc, hC', Category.assoc, Category.assoc]
    exact (isLimitDiagram_iff_of_iso uliftHorn22Iso.{u + 1}
      (horn22LeftConeIsoSquare.{u + 2}.hom ≫ uliftSquareIso.{u + 1}.inv ≫
        U2.map (squareOpIso.inv ≫ opFunctor.map σ))).2
      (hEq ▸ (isLimitDiagram_ulift_iff.{u + 1, u + 2} _).2 hPB1)
  let eDom : U2.obj (catInfinityRex.{u} : SSet.{u + 1}).op ≅
      simplicialNerveFunctor.obj rexOpSimplicial.{u} :=
    U2.mapIso (opFunctor.mapIso catInfinityRexNerveIso.{u}.symm) ≪≫
    U2.mapIso (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} catInfinityRexSimplicial.{u})) ≪≫
    coherentYonedaLiftNerveIso (NativeCoherentOpposite.O catInfinityRexSimplicial.{u}) ≪≫
    simplicialNerveFunctor.mapIso (liftOppositeIso' catInfinityRexSimplicial.{u})
  let : (U2.obj (catInfinityRex.{u} : SSet.{u + 1}).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  let : (simplicialNerveFunctor.obj rexOpSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rexOpSimplicial.{u}) _ _
      kanComplex_rexOpSimplicial_hom
  let : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) _ _
      kanComplex_rTopSimplicial_hom
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have heDomCat : SimplicialMap.IsCategoricalEquivalence eDom.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  have heCodCat : SimplicialMap.IsCategoricalEquivalence rTopNerveIso.{u}.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  let q₀ := uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫ eDom.hom
  have hq₀ : IsPullbackSquare q₀ := by
    have hComp : ∀ (g : U2.obj (catInfinityRex.{u} : SSet.{u + 1}).op ⟶
          simplicialNerveFunctor.obj rexOpSimplicial.{u})
        (_ : SimplicialMap.IsCategoricalEquivalence g),
        IsPullbackSquare (uliftSquareIso.{u + 1}.inv ≫
          U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫ g) := by
      intro g hg
      change IsLimitDiagram (horn22LeftConeIsoSquare.{u + 2}.hom ≫
        uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫ g)
      have hEq : horn22LeftConeIsoSquare.{u + 2}.hom ≫
          uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫ g =
          (horn22LeftConeIsoSquare.{u + 2}.hom ≫ uliftSquareIso.{u + 1}.inv ≫
            U2.map (squareOpIso.inv ≫ opFunctor.map σ)) ≫ g := by
        simp only [Category.assoc]
      rw [hEq]
      exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hg _).2 hPB2
    exact hComp eDom.hom heDomCat
  have hPres := isPullbackSquare_covPresheafEnrichedFunctor q₀ hq₀
  have heDom : eDom.hom =
      U2.map (opFunctor.map catInfinityRexNerveIso.{u}.inv) ≫
      U2.map (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} catInfinityRexSimplicial.{u})).hom ≫
      (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O catInfinityRexSimplicial.{u})).hom ≫
      simplicialNerveFunctor.map (liftOppositeIso catInfinityRexSimplicial.{u}) := by
    dsimp only [eDom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rfl
  have hFinal : uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫
      covPresheafNerveFunctor.{u} =
      (q₀ ≫ simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u}) ≫ rTopNerveIso.{u}.hom := by
    dsimp only [covPresheafNerveFunctor, q₀]
    rw [heDom]
    simp only [Category.assoc]
  rw [hFinal]
  change IsLimitDiagram (horn22LeftConeIsoSquare.{u + 2}.hom ≫
    (q₀ ≫ simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u}) ≫ rTopNerveIso.{u}.hom)
  rw [← Category.assoc (horn22LeftConeIsoSquare.{u + 2}.hom)]
  exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence heCodCat _).2 hPres

private def rexHomVert {X Y : catInfinityRexSimplicial.{u}} (g : X.1.1 ⟶ Y.1.1)
    (hg : IsRightExact g) : (X ⟶[SSet.{u + 1}] Y) _⦋0⦌ :=
  letI : X.1.1.Quasicategory := X.1.2
  letI : Y.1.1.Quasicategory := Y.1.2
  letI : ((ihom X.1.1).obj Y.1.1).Quasicategory := quasicategory_ihom _ _
  letI : (rexFunctors X.1.1 Y.1.1 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  (catInfinityRexHomIso X Y).inv.app (op ⦋0⦌)
    (ULift.up (⟨⟨SSet.functionSpaceVertexEquiv X.1.1 Y.1.1 g, (mem_rexFunctors_zero _).2
      (by simpa only [Equiv.symm_apply_apply] using hg)⟩,
      fun e0 ↦ by
        let vx : (rexFunctors X.1.1 Y.1.1 : SSet.{u}) _⦋0⦌ :=
          ⟨SSet.functionSpaceVertexEquiv X.1.1 Y.1.1 g, (mem_rexFunctors_zero _).2
            (by simpa only [Equiv.symm_apply_apply] using hg)⟩
        have hDeg : (rexFunctors X.1.1 Y.1.1 : SSet.{u}).map e0.op vx = (Edge.id vx).edge := by
          have he0 : e0 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            apply Fin.ext
            have hlt : (e0.toOrderHom i).val < 1 := by
              simpa only [SimplexCategory.len_mk] using (e0.toOrderHom i).isLt
            have h0 : (0 : Fin (⦋0⦌.len + 1)).val = 0 := by simp [SimplexCategory.len_mk]
            change (e0.toOrderHom i).val = (0 : Fin (⦋0⦌.len + 1)).val
            omega
          rw [he0]; rfl
        refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
        rw [hDeg, isIso_homMk_mk'_iff', HomotopyCategory.homMk_id]
        infer_instance⟩ : rexFunctorCore X.1.1 Y.1.1 _⦋0⦌))

private theorem enrichedFunctor_map_congr {V : Type*} [Category V] [MonoidalCategory V]
    {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    {F G : EnrichedFunctor V C D} (h : F = G) {x y : C} {a b : D}
    (hFa : F.obj x = a) (hFb : F.obj y = b) (hGa : G.obj x = a) (hGb : G.obj y = b) :
    F.map x y ≫ eqToHom (by rw [hFa, hFb]) = G.map x y ≫ eqToHom (by rw [hGa, hGb]) := by
  subst h; rfl

private theorem homMap_comp3 {C₁ C₂ C₃ C₄ : SmallSimplicialCategory.{v}}
    (e : EnrichedFunctor SSet.{v} (cosimplicialThickening.{v} ^⦋1⦌) C₁)
    (G1 : EnrichedFunctor SSet.{v} C₁ C₂)
    (G2 : EnrichedFunctor SSet.{v} C₂ C₃)
    (G3 : EnrichedFunctor SSet.{v} C₃ C₄)
    {a₁ b₁ : C₁} (ha₁ : e.obj coherentIntervalSource = a₁)
    (hb₁ : e.obj coherentIntervalTarget = b₁)
    {a₂ b₂ : C₂} (ha₂ : G1.obj a₁ = a₂) (hb₂ : G1.obj b₁ = b₂)
    {a₃ b₃ : C₃} (ha₃ : G2.obj a₂ = a₃) (hb₃ : G2.obj b₂ = b₃)
    {a₄ b₄ : C₄} (ha₄ : G3.obj a₃ = a₄) (hb₄ : G3.obj b₃ = b₄)
    (ha : (((e.comp SSet.{v} G1).comp SSet.{v} G2).comp SSet.{v} G3).obj
      coherentIntervalSource = a₄)
    (hb : (((e.comp SSet.{v} G1).comp SSet.{v} G2).comp SSet.{v} G3).obj
      coherentIntervalTarget = b₄) :
    RightMappingComparison.homMap
      (((e.comp SSet.{v} G1).comp SSet.{v} G2).comp SSet.{v} G3) ha hb =
    RightMappingComparison.homMap e ha₁ hb₁ ≫
    G1.map a₁ b₁ ≫ eqToHom (by rw [ha₂, hb₂]) ≫
    G2.map a₂ b₂ ≫ eqToHom (by rw [ha₃, hb₃]) ≫
    G3.map a₃ b₃ ≫ eqToHom (by rw [ha₄, hb₄]) := by
  subst ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ ha₄ hb₄
  dsimp only [RightMappingComparison.homMap, EnrichedFunctor.comp]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem covPresheafNerveFunctor_edge_eq {X Y : catInfinityRexSimplicial.{u}}
    (g : X.1.1 ⟶ Y.1.1) (hg : IsRightExact g) (edge : CoherentNerveEdge X Y)
    (hEdgeVal : coherentNerveEdgeEquiv X Y edge = rexHomVert g hg) :
    letI : X.1.1.Quasicategory := X.1.2
    letI : Y.1.1.Quasicategory := Y.1.2
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (SSet.yonedaEquiv.symm
          (catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) (SSet.yonedaEquiv edge.val)))) ≫
      covPresheafNerveFunctor.{u} =
      geometricMorphismEdge (covPresheafRestrictionGeometricMorphism X.2 hg) := by
  let eN : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}) _⦋1⦌ :=
    SSet.yonedaEquiv edge.val
  let : X.1.1.Quasicategory := X.1.2
  let : Y.1.1.Quasicategory := Y.1.2
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  have hNerve : ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (SSet.yonedaEquiv.symm (catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) eN))) ≫
      covPresheafNerveFunctor.{u}) ≫ rTop.{u}.ι =
      SSet.yonedaEquiv.symm (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion |>.app (op ⦋1⦌)
        ((simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u}).app (op ⦋1⦌)
          ((simplicialNerveFunctor.map (liftOppositeIso catInfinityRexSimplicial.{u})).app (op ⦋1⦌)
            ((coherentYonedaLiftNerveIso (NativeCoherentOpposite.O catInfinityRexSimplicial.{u})).hom.app
              (op ⦋1⦌)
              (ULift.up ((simplicialNerveOppositeIso
                (ForgetEnrichment SSet.{u + 1} catInfinityRexSimplicial.{u})).hom.app (op ⦋1⦌)
                (opObjEquiv.symm eN))))))) := by
    have hY : SSet.yonedaEquiv.symm (catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) eN) =
        SSet.yonedaEquiv.symm eN ≫ catInfinityRexNerveIso.{u}.hom := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hCancel : opFunctor.map (SSet.yonedaEquiv.symm (catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) eN)) ≫
        opFunctor.map catInfinityRexNerveIso.{u}.inv =
        opFunctor.map (SSet.yonedaEquiv.symm eN) := by
      rw [hY, ← opFunctor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h1 : (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map (SSet.yonedaEquiv.symm (catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) eN))) ≫
        U2.map (opFunctor.map catInfinityRexNerveIso.{u}.inv) =
        SSet.yonedaEquiv.symm (ULift.up (opObjEquiv.symm eN)) := by
      rw [← U2.map_comp, Category.assoc, hCancel]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply ULift.ext
      apply opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (SSet.yonedaEquiv.symm eN).app (op ⦋1⦌)
          (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)))) = eN
      have hId1 : opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) =
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) := by
        apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hId1]
      exact Equiv.apply_symm_apply SSet.yonedaEquiv eN
    dsimp only [covPresheafNerveFunctor]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, rTopNerveIso_hom_ι]
    rw [← Category.assoc (U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫ _)),
      ← Category.assoc ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv), h1]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rfl
  let f0 : (X ⟶[SSet.{u + 1}] Y) _⦋0⦌ := rexHomVert g hg
  have hf0Inc : (homIncRex X Y).app (op ⦋0⦌) f0 =
      SSet.functionSpaceVertexEquiv (U1.obj X.1.1) (U1.obj Y.1.1) (U1.map g) := by
    have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app (catInfinityRexHomIso_hom_comp X Y) (op ⦋0⦌)) f0
    dsimp only [homIncRex]
    rw [← hComp]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hInv : ∀ x, (catInfinityRexHomIso X Y).hom.app (op ⦋0⦌)
        ((catInfinityRexHomIso X Y).inv.app (op ⦋0⦌) x) = x := fun x ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (catInfinityRexHomIso X Y).inv_hom_id (op ⦋0⦌)) x
    change (simplicialULiftExpComparison X.1.1 Y.1.1).app (op ⦋0⦌)
        ((U1.map (equivalenceCore ((ihom X.1.1).obj Y.1.1)).ι).app (op ⦋0⦌)
          ((rexCoreInclusion X.1.1 Y.1.1).app (op ⦋0⦌)
            ((catInfinityRexHomIso X Y).hom.app (op ⦋0⦌)
              ((catInfinityRexHomIso X Y).inv.app (op ⦋0⦌) _)))) = _
    rw [hInv]
    change (simplicialULiftExpComparison X.1.1 Y.1.1).app (op ⦋0⦌)
        (ULift.up (SSet.functionSpaceVertexEquiv X.1.1 Y.1.1 g)) = _
    rw [simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply]
  have hRes : (covPresheafRestrictionInternal X.1.1 Y.1.1).app (op ⦋0⦌)
      ((homIncRex X Y).app (op ⦋0⦌) f0) =
      SSet.functionSpaceVertexEquiv (covPresheaves Y.1.1) (covPresheaves X.1.1)
        (covPresheafRestriction g) := by
    rw [hf0Inc]
    exact covPresheafRestrictionInternal_vertex (U1.map g)
  have hLift : ((rTopSubcategory.{u}.inclusion.map _ _ ≫
      catInfinity.homInclusion _ _).app (op ⦋0⦌)
      ((covPresheafEnrichedFunctor.{u}.map (op (ULift.up Y)) (op (ULift.up X))).app (op ⦋0⦌)
        (ULift.up f0 : ((op (ULift.up Y) : rexOpSimplicial.{u}) ⟶[SSet.{u + 2}]
          op (ULift.up X)).obj (op ⦋0⦌)))) =
      (simplicialULiftExpComparison (covPresheaves Y.1.1) (covPresheaves X.1.1)).app (op ⦋0⦌)
        (ULift.up (SSet.functionSpaceVertexEquiv (covPresheaves Y.1.1) (covPresheaves X.1.1)
          (covPresheafRestriction g))) := by
    have hEq : covPresheafEnrichedFunctor.{u}.map (op (ULift.up Y)) (op (ULift.up X)) ≫
        rTopSubcategory.{u}.inclusion.map _ _ ≫ catInfinity.homInclusion _ _ =
        U2.map (homIncRex X Y ≫ covPresheafRestrictionInternal X.1.1 Y.1.1) ≫
          simplicialULiftExpComparison (covPresheaves Y.1.1) (covPresheaves X.1.1) := by
      let PY := RTopStrict.of (isInfinityTopos_covPresheaves Y.1.1)
      let PX := RTopStrict.of (isInfinityTopos_covPresheaves X.1.1)
      have hSpec : (rTopHomIso PY PX).hom ≫ coreLift PY.val PX.val = homLift PY.val PX.val :=
        (exists_homIso PY.val PX.val).choose_spec
      change (U2.map (covPresheafMapToCore X Y) ≫ (rTopHomIso PY PX).inv) ≫ homLift PY.val PX.val = _
      rw [← hSpec, Category.assoc, Iso.inv_hom_id_assoc, covPresheafMapToCore_coreLift]
      simp only [homIncRex, Category.assoc]
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋0⦌))
      (ULift.up f0 : ((op (ULift.up Y) : rexOpSimplicial.{u}) ⟶[SSet.{u + 2}]
        op (ULift.up X)).obj (op ⦋0⦌))
    exact hApp.trans (congrArg ((simplicialULiftExpComparison _ _).app (op ⦋0⦌) ∘ ULift.up) hRes)
  let eOp : (simplicialNerveFunctor.obj (NativeCoherentOpposite.O catInfinityRexSimplicial.{u})) _⦋1⦌ :=
    (simplicialNerveOppositeIso
      (ForgetEnrichment SSet.{u + 1} catInfinityRexSimplicial.{u})).hom.app (op ⦋1⦌)
      (opObjEquiv.symm eN)
  let eLift : (simplicialNerveFunctor.obj
      (coherentYonedaLift (NativeCoherentOpposite.O catInfinityRexSimplicial.{u}))) _⦋1⦌ :=
    (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O catInfinityRexSimplicial.{u})).hom.app
      (op ⦋1⦌) (ULift.up eOp)
  let eRTop : (simplicialNerveFunctor.obj catInfinitySimplicial.{u + 1}) _⦋1⦌ :=
    ((eLift.comp SSet.{u + 2} (liftOppositeIso catInfinityRexSimplicial.{u})).comp SSet.{u + 2}
      covPresheafEnrichedFunctor.{u}).comp SSet.{u + 2} rTopSubcategory.{u}.inclusion
  let PY := covPresheafEnrichedFunctor.{u}.obj (op (ULift.up Y))
  let PX := covPresheafEnrichedFunctor.{u}.obj (op (ULift.up X))
  have heSrc : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).δ 1 eN =
      (coherentNerveVertexEquiv catInfinityRexSimplicial.{u}).symm X := by
    have h := congrArg (coherentNerveVertexEquiv catInfinityRexSimplicial.{u}).symm edge.property.1
    rw [Equiv.symm_apply_apply] at h
    exact (stdSimplex.yonedaEquiv_δ_comp edge.val 1).symm.trans h
  have heTgt : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).δ 0 eN =
      (coherentNerveVertexEquiv catInfinityRexSimplicial.{u}).symm Y := by
    have h := congrArg (coherentNerveVertexEquiv catInfinityRexSimplicial.{u}).symm edge.property.2
    rw [Equiv.symm_apply_apply] at h
    exact (stdSimplex.yonedaEquiv_δ_comp edge.val 0).symm.trans h
  have hx0 : eN.obj coherentIntervalSource = X :=
    (coherentNerveVertexEquiv_eval (C := catInfinityRexSimplicial.{u})
      ((simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).δ 1 eN)).symm.trans
      (by rw [heSrc, Equiv.apply_symm_apply])
  have hy0 : eN.obj coherentIntervalTarget = Y :=
    (coherentNerveVertexEquiv_eval (C := catInfinityRexSimplicial.{u})
      ((simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).δ 0 eN)).symm.trans
      (by rw [heTgt, Equiv.apply_symm_apply])
  have hxOp : eOp.obj coherentIntervalSource = op Y := congrArg op hy0
  have hyOp : eOp.obj coherentIntervalTarget = op X := congrArg op hx0
  let := HigherToposTheory.coherentYonedaLiftObjectEnrichment
    (B := NativeCoherentOpposite.O catInfinityRexSimplicial.{u})
  have hPre := HigherToposTheory.nerveSimplexEquiv_precomp
    (NativeCoherentOpposite.O catInfinityRexSimplicial.{u}) (op ⦋1⦌) (ULift.up eOp)
  simp only [HigherToposTheory.ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hPre
  have hxLift : eLift.obj coherentIntervalSource = ULift.up (op Y) :=
    (congrArg (fun F ↦ F.obj coherentIntervalSource.{u + 1}) hPre).trans (congrArg ULift.up hxOp)
  have hyLift : eLift.obj coherentIntervalTarget = ULift.up (op X) :=
    (congrArg (fun F ↦ F.obj coherentIntervalTarget.{u + 1}) hPre).trans (congrArg ULift.up hyOp)
  have hxR : eRTop.obj coherentIntervalSource = PY.val := by
    change (covPresheafEnrichedFunctor.{u}.obj
      ((liftOppositeIso catInfinityRexSimplicial.{u}).obj (eLift.obj coherentIntervalSource))).val =
      PY.val
    rw [hxLift]; rfl
  have hyR : eRTop.obj coherentIntervalTarget = PX.val := by
    change (covPresheafEnrichedFunctor.{u}.obj
      ((liftOppositeIso catInfinityRexSimplicial.{u}).obj (eLift.obj coherentIntervalTarget))).val =
      PX.val
    rw [hyLift]; rfl
  have hPropE : coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
      (stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.yonedaEquiv.symm eRTop)) = PY.val ∧
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (stdSimplex.map (SimplexCategory.δ 0) ≫ SSet.yonedaEquiv.symm eRTop)) = PX.val := by
    change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eRTop)) = PY.val ∧
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eRTop)) = PX.val
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact ⟨(coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{u + 1}) _).trans hxR,
      (coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{u + 1}) _).trans hyR⟩
  have hEdgeEq : ((catInfinity.edgeEquiv PY.val PX.val) ⟨SSet.yonedaEquiv.symm eRTop, hPropE⟩) =
      covPresheafRestriction g := by
    apply (catInfinity.homVertexEquiv PY.val PX.val).symm.injective
    rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    have hHomInc := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app
      (catInfinity.homInclusion PY.val PX.val)).1 inferInstance (op ⦋0⦌))
    apply hHomInc
    have hR : (catInfinity.homInclusion PY.val PX.val).app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv PY.val PX.val).symm (covPresheafRestriction g)) =
        (simplicialULiftExpComparison (covPresheaves Y.1.1) (covPresheaves X.1.1)).app (op ⦋0⦌)
          (ULift.up (SSet.functionSpaceVertexEquiv (covPresheaves Y.1.1) (covPresheaves X.1.1)
            (covPresheafRestriction g))) := by
      have hPt := ConcreteCategory.congr_hom (NatTrans.congr_app
        (catInfinity.homPointEquiv_homInclusion (C := PY.val) (D := PX.val)
          (covPresheafRestriction g)) (op ⦋0⦌)) PUnit.unit
      refine hPt.trans ?_
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      have hU2 := uncurry_yoneda_simplicialULiftExpComparison2
        (X := covPresheaves Y.1.1) (Y := covPresheaves X.1.1) (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv (covPresheaves Y.1.1) (covPresheaves X.1.1)
          (covPresheafRestriction g))
      refine Eq.trans ?_ hU2.symm
      rw [uncurry_functionSpaceVertex, U2.map_comp, ← Category.assoc, ← Category.assoc,
        Category.assoc (_ ◁ _), Functor.Monoidal.μ_fst, whiskerLeft_fst]
      have hLhs : SSet.yonedaEquiv.symm ((curry' (U2.map (covPresheafRestriction g))).app (op ⦋0⦌) PUnit.unit) =
          (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u + 2})) ≫
            curry' (U2.map (covPresheafRestriction g)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      change uncurry (SSet.yonedaEquiv.symm
          ((curry' (U2.map (covPresheafRestriction g))).app (op ⦋0⦌) PUnit.unit)) = _
      rw [hLhs, uncurry_natural_left]
      change (U2.obj (covPresheaves Y.1.1) ◁ CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u + 2})) ≫
          uncurry (curry ((ρ_ (U2.obj (covPresheaves Y.1.1))).hom ≫ U2.map (covPresheafRestriction g))) = _
      rw [uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst]
    rw [hR, ← hLift]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    apply congrArg ((catInfinity.homInclusion PY.val PX.val).app (op ⦋0⦌))
    have hMid := coherentNerveEdgeEquiv_vertex edge.val edge.property eN rfl hx0 hy0
    rw [hEdgeVal] at hMid
    rw [coherentNerveEdgeEquiv_vertex (SSet.yonedaEquiv.symm eRTop) hPropE eRTop
      (Equiv.apply_symm_apply _ _) hxR hyR]
    have hStep1 : eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
        RightMappingComparison.homMap eOp hxOp hyOp =
        eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
        RightMappingComparison.homMap eN hx0 hy0 := by
      have hSub : Subsingleton (𝟙_ SSet.{u + 1} ⟶
          (coherentIntervalSource.{u + 1} ⟶[SSet.{u + 1}] coherentIntervalTarget)) :=
        ⟨fun a b ↦ (cancel_mono coherentIntervalPathIso.inv).1
          (CartesianMonoidalCategory.toUnit_unique _ _)⟩
      have hOpMap : eOp.map coherentIntervalSource coherentIntervalTarget =
          EnrichedFunctor.map (NativeCoherentOpposite.revForward ⦋1⦌)
            coherentIntervalSource coherentIntervalTarget ≫
          eN.map coherentIntervalSource coherentIntervalTarget := rfl
      have hEq1 : eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
          EnrichedFunctor.map (NativeCoherentOpposite.revForward ⦋1⦌)
            coherentIntervalSource coherentIntervalTarget =
          eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} :=
        hSub.elim _ _
      dsimp only [RightMappingComparison.homMap]
      rw [← Category.assoc, ← Category.assoc]
      change (eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
          eOp.map coherentIntervalSource coherentIntervalTarget) ≫ eqToHom _ =
        (eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
          eN.map coherentIntervalSource coherentIntervalTarget) ≫ eqToHom _
      rw [hOpMap, ← Category.assoc, hEq1]
    have hStep2 : SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} ≫
        RightMappingComparison.homMap eLift hxLift hyLift) = ULift.up f0 := by
      have hMapPre : EnrichedFunctor.map (uliftOrdinalEnrichedFunctor.{u + 1, u + 2} 1)
          coherentIntervalSource.{u + 1} coherentIntervalTarget.{u + 1} ≫
          RightMappingComparison.homMap eLift hxLift hyLift =
          U2.map (RightMappingComparison.homMap eOp hxOp hyOp) := by
        have hm := enrichedFunctor_map_congr hPre
          (a := ULift.up (op Y)) (b := ULift.up (op X))
          (x := coherentIntervalSource.{u + 1}) (y := coherentIntervalTarget.{u + 1})
          hxLift hyLift (congrArg ULift.up hxOp) (congrArg ULift.up hyOp)
        refine Eq.trans ?_ (hm.trans ?_)
        · dsimp only [RightMappingComparison.homMap]
          change _ ≫ eLift.map coherentIntervalSource coherentIntervalTarget ≫ eqToHom _ =
            (_ ≫ eLift.map coherentIntervalSource coherentIntervalTarget) ≫ eqToHom _
          rw [Category.assoc]
        · dsimp only [RightMappingComparison.homMap]
          change U2.map (eOp.map coherentIntervalSource coherentIntervalTarget) ≫ eqToHom _ =
            U2.map (eOp.map coherentIntervalSource coherentIntervalTarget ≫ eqToHom _)
          rw [U2.map_comp, eqToHom_map]
      have hSub2 : Subsingleton (𝟙_ SSet.{u + 2} ⟶
          (coherentIntervalSource.{u + 2} ⟶[SSet.{u + 2}] coherentIntervalTarget)) :=
        ⟨fun a b ↦ (cancel_mono coherentIntervalPathIso.inv).1
          (CartesianMonoidalCategory.toUnit_unique _ _)⟩
      have hPathLift : Functor.LaxMonoidal.ε U2 ≫
          U2.map (eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1}) ≫
          EnrichedFunctor.map (uliftOrdinalEnrichedFunctor.{u + 1, u + 2} 1)
            coherentIntervalSource.{u + 1} coherentIntervalTarget.{u + 1} =
          eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} :=
        hSub2.elim _ _
      rw [← hPathLift, Category.assoc, Category.assoc, hMapPre, ← U2.map_comp, hStep1]
      have hEps : (Functor.LaxMonoidal.ε U2).app (op ⦋0⦌) PUnit.unit =
          ULift.up (PUnit.unit : (𝟙_ SSet.{u + 1}).obj (op ⦋0⦌)) := by
        rcases ((Functor.LaxMonoidal.ε U2).app (op ⦋0⦌) PUnit.unit) with ⟨⟨⟩⟩; rfl
      change (U2.map (eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
        RightMappingComparison.homMap eN hx0 hy0)).app (op ⦋0⦌)
        ((Functor.LaxMonoidal.ε U2).app (op ⦋0⦌) PUnit.unit) = ULift.up f0
      rw [hEps]
      exact congrArg ULift.up hMid.symm
    have hStep3 : RightMappingComparison.homMap eRTop hxR hyR =
        RightMappingComparison.homMap eLift hxLift hyLift ≫
        (liftOppositeIso catInfinityRexSimplicial.{u}).map (ULift.up (op Y)) (ULift.up (op X)) ≫
        covPresheafEnrichedFunctor.{u}.map (op (ULift.up Y)) (op (ULift.up X)) ≫
        rTopSubcategory.{u}.inclusion.map PY PX := by
      have hRaw := homMap_comp3 eLift
        (liftOppositeIso catInfinityRexSimplicial.{u})
        covPresheafEnrichedFunctor.{u}
        rTopSubcategory.{u}.inclusion
        hxLift hyLift (a₂ := (op (ULift.up Y) : rexOpSimplicial.{u}))
        (b₂ := (op (ULift.up X) : rexOpSimplicial.{u})) rfl rfl
        (a₃ := PY) (b₃ := PX) rfl rfl
        (a₄ := PY.val) (b₄ := PX.val) rfl rfl hxR hyR
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hRaw
      exact hRaw
    have hUnitComp : ∀ {A B : SSet.{u + 2}} (a : 𝟙_ SSet.{u + 2} ⟶ A) (b : A ⟶ B),
        SSet.unitHomEquiv B (a ≫ b) = b.app (op ⦋0⦌) (SSet.unitHomEquiv A a) :=
      fun _ _ ↦ rfl
    rw [hStep3, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      hUnitComp, hUnitComp, hUnitComp, hStep2]
    rfl
  have hEdgeS : (SSet.yonedaEquiv.symm eRTop : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) =
      ((catInfinity.edgeEquiv PY.val PX.val).symm (covPresheafRestriction g)).val := by
    rw [← hEdgeEq, Equiv.symm_apply_apply]
  exact hNerve.trans hEdgeS

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Presheaf pullback existence (under HTT Lemma 6.3.4.4):**
Every cospan of presheaf restriction geometric morphisms
`Fun(B₁↑, 𝒮) ⟶ Fun(A↑, 𝒮) ← Fun(B₂↑, 𝒮)` induced by right exact functors `g₁ : A ⟶ B₁`,
`g₂ : A ⟶ B₂` between small quasicategories admitting finite colimits admits a pullback square in
`rTop.{u}`. -/
theorem exists_isPullbackSquare_covPresheafRestriction
    (h6344 : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (catInfinityLex.{u} : SSet.{u + 1}))
    {A B₁ B₂ : SSet.{u}} [A.Quasicategory] [B₁.Quasicategory] [B₂.Quasicategory]
    (hA : AdmitsFiniteColimits A) (hB₁ : AdmitsFiniteColimits B₁) (hB₂ : AdmitsFiniteColimits B₂)
    (g₁ : A ⟶ B₁) (hg₁ : IsRightExact g₁) (g₂ : A ⟶ B₂) (hg₂ : IsRightExact g₂) :
    ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (wx : Edge w (toposVertex (isInfinityTopos_covPresheaves B₁)))
      (wy : Edge w (toposVertex (isInfinityTopos_covPresheaves B₂)))
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧
        IsSquareWithSides s wx wy
          (rTopSide (covPresheafRestrictionGeometricMorphism hA hg₁))
          (rTopSide (covPresheafRestrictionGeometricMorphism hA hg₂)) := by
  let : (catInfinityRex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityRex
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let XA : catInfinityRexSimplicial.{u} := ⟨⟨A, inferInstance⟩, hA⟩
  let XB₁ : catInfinityRexSimplicial.{u} := ⟨⟨B₁, inferInstance⟩, hB₁⟩
  let XB₂ : catInfinityRexSimplicial.{u} := ⟨⟨B₂, inferInstance⟩, hB₂⟩
  let edge₁ : CoherentNerveEdge XA XB₁ := (coherentNerveEdgeEquiv XA XB₁).symm (rexHomVert g₁ hg₁)
  let edge₂ : CoherentNerveEdge XA XB₂ := (coherentNerveEdgeEquiv XA XB₂).symm (rexHomVert g₂ hg₂)
  let e₁N : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}) _⦋1⦌ := SSet.yonedaEquiv edge₁.val
  let e₂N : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}) _⦋1⦌ := SSet.yonedaEquiv edge₂.val
  let e₁ : (catInfinityRex.{u} : SSet.{u + 1}) _⦋1⦌ := catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) e₁N
  let e₂ : (catInfinityRex.{u} : SSet.{u + 1}) _⦋1⦌ := catInfinityRexNerveIso.{u}.hom.app (op ⦋1⦌) e₂N
  have he₁Src' : (catInfinityRex.{u} : SSet.{u + 1}).δ 1 e₁ =
      catInfinityRexNerveIso.{u}.hom.app (op ⦋0⦌) ((coherentNerveVertexEquiv _).symm XA) := by
    have h1 : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).δ 1 e₁N =
        (coherentNerveVertexEquiv _).symm XA := by
      have h := congrArg (coherentNerveVertexEquiv catInfinityRexSimplicial.{u}).symm edge₁.property.1
      rw [Equiv.symm_apply_apply] at h
      exact (stdSimplex.yonedaEquiv_δ_comp edge₁.val 1).symm.trans h
    rw [← h1]; exact (natTrans_naturality_app catInfinityRexNerveIso.{u}.hom _ e₁N).symm
  have he₂Src' : (catInfinityRex.{u} : SSet.{u + 1}).δ 1 e₂ =
      catInfinityRexNerveIso.{u}.hom.app (op ⦋0⦌) ((coherentNerveVertexEquiv _).symm XA) := by
    have h2 : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).δ 1 e₂N =
        (coherentNerveVertexEquiv _).symm XA := by
      have h := congrArg (coherentNerveVertexEquiv catInfinityRexSimplicial.{u}).symm edge₂.property.1
      rw [Equiv.symm_apply_apply] at h
      exact (stdSimplex.yonedaEquiv_δ_comp edge₂.val 1).symm.trans h
    rw [← h2]; exact (natTrans_naturality_app catInfinityRexNerveIso.{u}.hom _ e₂N).symm
  let span : (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶ (catInfinityRex.{u} : SSet.{u + 1}) :=
    SSet.horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm e₂) (SSet.yonedaEquiv.symm e₁) (by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact he₂Src'.trans he₁Src'.symm)
  have hSmallHorn : FunctorToTypes.Small.{u} (horn 2 (0 : Fin 3) : SSet.{u + 1}) := fun n ↦ by
    have : Finite ((horn 2 (0 : Fin 3) : SSet.{u + 1}).obj n) := inferInstance
    infer_instance
  obtain ⟨c, hcBase, hcColim⟩ :=
    admitsSmallColimits_catInfinityRex_of_catInfinityLex h6344 span
  let σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (catInfinityRex.{u} : SSet.{u + 1}) :=
    horn20RightConeIsoSquare.{u + 1}.inv ≫ c
  have hσPush : IsPushoutSquare σ := by
    change IsColimitDiagram (horn20RightConeIsoSquare.{u + 1}.hom ≫
      horn20RightConeIsoSquare.{u + 1}.inv ≫ c)
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact hcColim
  let s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2}) :=
    uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ) ≫
      covPresheafNerveFunctor.{u}
  have hsPB : IsPullbackSquare s := isPullbackSquare_covPresheafNerveFunctor σ hσPush
  have hσBot : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm e₂ := by
    have hι0 : (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) ≫
        horn20RightConeIsoSquare.{u + 1}.inv =
        SSet.horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app (horn 2 (0 : Fin 3) : SSet.{u + 1}) := by
      rw [Iso.comp_inv_eq]
      rw [← cancel_mono squareIsoNerve.{u + 1}.hom, Category.assoc, Category.assoc]
      change SSet.ι₀ ≫ squareIsoNerve.{u + 1}.hom = SSet.horn₂₀.ι₀₁ ≫
        simplicialJoinInl (horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom
      rw [horn20RightConeIsoSquare_hom_inl]
      apply nerve_poset_hom_ext; intro y
      apply CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0; subst hi
      obtain ⟨k, hk⟩ : ∃ k : Fin 2, SSet.stdSimplex.obj₀Equiv y = k := ⟨_, rfl⟩
      have hy : y = SSet.stdSimplex.obj₀Equiv.symm k := by rw [← hk, Equiv.symm_apply_apply]
      subst hy; fin_cases k <;> rfl
    rw [← Category.assoc, hι0, Category.assoc, hcBase]
    exact SSet.horn₂₀.isPushout.inl_desc _ _ _
  have hσLeft : leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ σ = SSet.yonedaEquiv.symm e₁ := by
    have hL0 : leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.{u + 1}.inv =
        SSet.horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app (horn 2 (0 : Fin 3) : SSet.{u + 1}) := by
      rw [Iso.comp_inv_eq]
      rw [← cancel_mono squareIsoNerve.{u + 1}.hom, Category.assoc, Category.assoc]
      change leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ squareIsoNerve.{u + 1}.hom =
        SSet.horn₂₀.ι₀₂ ≫
        simplicialJoinInl (horn 2 (0 : Fin 3) : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom
      rw [horn20RightConeIsoSquare_hom_inl]
      apply nerve_poset_hom_ext; intro y
      apply CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0; subst hi
      obtain ⟨k, hk⟩ : ∃ k : Fin 2, SSet.stdSimplex.obj₀Equiv y = k := ⟨_, rfl⟩
      have hy : y = SSet.stdSimplex.obj₀Equiv.symm k := by rw [← hk, Equiv.symm_apply_apply]
      subst hy; fin_cases k <;> rfl
    rw [← Category.assoc, hL0, Category.assoc, hcBase]
    exact SSet.horn₂₀.isPushout.inr_desc _ _ _
  -- Assemble the square edges from `hσBot`, `hσLeft`, and `covPresheafNerveFunctor_edge_eq`
  let w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
    s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  have hBotS : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ s =
      geometricMorphismEdge (covPresheafRestrictionGeometricMorphism hA hg₁) := by
    have hFace : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ uliftSquareIso.{u + 1}.inv ≫
        U2.map squareOpIso.inv =
        (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫
            opFunctor.map (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}))) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply ULift.ext; apply Prod.ext <;> rfl
    have hComp : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ uliftSquareIso.{u + 1}.inv ≫
        U2.map (squareOpIso.inv ≫ opFunctor.map σ) =
        (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫
            opFunctor.map (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ σ)) := by
      rw [U2.map_comp squareOpIso.inv (opFunctor.map σ),
        ← Category.assoc (uliftSquareIso.{u + 1}.inv), ← Category.assoc, hFace,
        Category.assoc, ← U2.map_comp, Category.assoc, ← opFunctor.map_comp]
    rw [show s = (uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ)) ≫
        covPresheafNerveFunctor.{u} from by simp only [s, Category.assoc],
      ← Category.assoc, hComp, hσLeft, Category.assoc]
    exact covPresheafNerveFunctor_edge_eq (X := XA) (Y := XB₁) g₁ hg₁ edge₁ (Equiv.apply_symm_apply _ _)
  have hRightS : (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ s =
      geometricMorphismEdge (covPresheafRestrictionGeometricMorphism hA hg₂) := by
    have hFace : (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ uliftSquareIso.{u + 1}.inv ≫
        U2.map squareOpIso.inv =
        (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ _)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply ULift.ext; apply Prod.ext <;> rfl
    have hComp : (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ uliftSquareIso.{u + 1}.inv ≫
        U2.map (squareOpIso.inv ≫ opFunctor.map σ) =
        (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          U2.map ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.ι₀ ≫ σ)) := by
      rw [U2.map_comp squareOpIso.inv (opFunctor.map σ),
        ← Category.assoc (uliftSquareIso.{u + 1}.inv), ← Category.assoc, hFace,
        Category.assoc, ← U2.map_comp, Category.assoc, ← opFunctor.map_comp]
    rw [show s = (uliftSquareIso.{u + 1}.inv ≫ U2.map (squareOpIso.inv ≫ opFunctor.map σ)) ≫
        covPresheafNerveFunctor.{u} from by simp only [s, Category.assoc],
      ← Category.assoc, hComp, hσBot, Category.assoc]
    exact covPresheafNerveFunctor_edge_eq (X := XA) (Y := XB₂) g₂ hg₂ edge₂ (Equiv.apply_symm_apply _ _)
  have hδ1 : ∀ f : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
      (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv f) =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := fun f ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp f 1]
    change f.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))) = _
    congr 1; apply stdSimplex.ext; intro j; fin_cases j; rfl
  have hδ0 : ∀ f : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
      (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv f) =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := fun f ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp f 0]
    change f.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))) = _
    congr 1; apply stdSimplex.ext; intro j; fin_cases j; rfl
  let wxEdge : Edge w (toposVertex (isInfinityTopos_covPresheaves B₁)) :=
    Edge.mk (SSet.yonedaEquiv ((SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ s))
      (hδ1 _)
      (by
        rw [hδ0]
        have hV := congrArg (fun f : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hBotS
        refine hV.trans ?_
        rw [← hδ1]
        exact (rTopSide (covPresheafRestrictionGeometricMorphism hA hg₁)).src_eq)
  let wyEdge : Edge w (toposVertex (isInfinityTopos_covPresheaves B₂)) :=
    Edge.mk (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ s))
      (hδ1 _)
      (by
        rw [hδ0]
        have hV := congrArg (fun f : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hRightS
        refine hV.trans ?_
        rw [← hδ1]
        exact (rTopSide (covPresheafRestrictionGeometricMorphism hA hg₂)).src_eq)
  refine ⟨w, wxEdge, wyEdge, s, hsPB, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rTopSide_edge]; exact hBotS.symm
  · rw [rTopSide_edge]; exact hRightS.symm

end

end HigherToposTheory.RTopPullbacks

module

import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import HigherToposTheory.Chapter1.EnrichedExponentialComparison
import HigherToposTheory.Chapter1.ClosedSelfEnrichment
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-! The interval product and exponential adjunction in the simplicial self-enrichment. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private local instance : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private local instance : EnrichedCategory SSet.{0} SSet.{0} :=
  EnrichedOrdinaryCategory.toEnrichedCategory

private abbrev interval : SSet.{0} := Δ[1]
private abbrev L := tensorLeft interval
private abbrev R := ihom interval

private local instance : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts R

private def constantFamily : 𝟭 SSet.{0} ⟶ R where
  app X := curry (snd interval X)
  naturality X Y f := by
    change f ≫ curry (snd interval Y) = curry (snd interval X) ≫ R.map f
    rw [← curry_natural_left, ← curry_natural_right, whiskerLeft_snd]

private def constantEnriched :
    EnrichedFunctor SSet.{0} SSet.{0} (TransportEnrichment R SSet.{0}) where
  obj X := X
  map X Y := constantFamily.app ((ihom X).obj Y)
  map_id X := by
    change (𝟭 SSet.{0}).map (eId SSet.{0} X) ≫ constantFamily.app ((ihom X).obj X) =
      Functor.LaxMonoidal.ε R ≫ R.map (eId SSet.{0} X)
    trans constantFamily.app (𝟙_ SSet.{0}) ≫ R.map (eId SSet.{0} X)
    · exact constantFamily.naturality _
    change Functor.LaxMonoidal.ε (𝟭 SSet.{0}) ≫ constantFamily.app (𝟙_ SSet.{0}) ≫
      R.map (eId SSet.{0} X) = _
    rw [NatTrans.IsMonoidal.unit_assoc]
  map_comp X Y Z := by
    change (𝟭 SSet.{0}).map (eComp SSet.{0} X Y Z) ≫ constantFamily.app ((ihom X).obj Z) =
      (constantFamily.app ((ihom X).obj Y) ⊗ₘ constantFamily.app ((ihom Y).obj Z)) ≫
        Functor.LaxMonoidal.μ R _ _ ≫ R.map (eComp SSet.{0} X Y Z)
    trans constantFamily.app _ ≫ R.map (eComp SSet.{0} X Y Z)
    · exact constantFamily.naturality _
    have ht := NatTrans.IsMonoidal.tensor (τ := constantFamily) ((ihom X).obj Y) ((ihom Y).obj Z)
    have ht' : constantFamily.app (((ihom X).obj Y) ⊗ ((ihom Y).obj Z)) =
        (constantFamily.app ((ihom X).obj Y) ⊗ₘ constantFamily.app ((ihom Y).obj Z)) ≫
          Functor.LaxMonoidal.μ R _ _ := by
      simpa only [Functor.LaxMonoidal.id_μ, Category.id_comp] using ht
    rw [← Category.assoc, ← ht']
    rfl


private abbrev enrichedR : EnrichedFunctor SSet.{0} SSet.{0} SSet.{0} :=
  constantEnriched.comp SSet.{0} (enrichedFunctorOfExpComparison R)

private def underlyingRIso : enrichedUnderlying enrichedR ≅ R :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    change (eHomEquiv SSet.{0}).symm ((eHomEquiv SSet.{0}) f ≫
      constantFamily.app ((ihom X).obj Y) ≫ enrichedExpComparison R X Y) = R.map f
    apply (eHomEquiv SSet.{0}).injective
    rw [Equiv.apply_symm_apply, enrichedOrdinaryCategorySelf_homEquiv,
      enrichedOrdinaryCategorySelf_homEquiv]
    change (𝟭 SSet.{0}).map (curry' f) ≫ constantFamily.app _ ≫ enrichedExpComparison R X Y = _
    rw [constantFamily.naturality_assoc]
    have hu : constantFamily.app (𝟙_ SSet.{0}) = Functor.LaxMonoidal.ε R :=
      NatTrans.IsMonoidal.unit (τ := constantFamily)
    rw [hu, enrichedExpComparison_curry'])

private def productExponentialAdjunction : L ⊣ enrichedUnderlying enrichedR :=
  (ihom.adjunction interval).ofNatIsoRight underlyingRIso.symm

private theorem uncurry_product {P Q X Y : SSet.{0}} (f : P ⟶ R.obj X) (g : Q ⟶ R.obj Y) :
    uncurry ((f ⊗ₘ g) ≫ Functor.LaxMonoidal.μ R X Y) =
      CartesianMonoidalCategory.lift
        (interval ◁ fst P Q ≫ uncurry f) (interval ◁ snd P Q ≫ uncurry g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, ← uncurry_natural_right, Category.assoc, Functor.Monoidal.μ_fst,
      CartesianMonoidalCategory.tensorHom_fst, ← uncurry_natural_left]
  · rw [lift_snd, ← uncurry_natural_right, Category.assoc, Functor.Monoidal.μ_snd,
      CartesianMonoidalCategory.tensorHom_snd, ← uncurry_natural_left]

private theorem canonicalComparison_eq (X Y : SSet.{0}) :
    enrichedAdjunctionHom productExponentialAdjunction X Y =
      (selfEnrichmentTensorIso interval X).hom.app Y := by
  have he := selfEnrichmentTensorIso_uncurry
    (x := interval) (a := X) (𝟙 ((ihom (interval ⊗ X)).obj Y))
  apply uncurry_injective (A := X)
  apply uncurry_injective (A := interval)
  refine Eq.trans ?_ (show uncurry (A := interval) (uncurry (A := X)
      ((selfEnrichmentTensorIso interval X).hom.app Y)) =
        (α_ interval X ((ihom (interval ⊗ X)).obj Y)).inv ≫ (ihom.ev (interval ⊗ X)).app Y from
    by simpa only [Category.id_comp, uncurry_id_eq_ev] using he).symm

  change uncurry (A := interval) (uncurry (A := X)
      ((constantFamily.app ((ihom (interval ⊗ X)).obj Y) ≫
        enrichedExpComparison R (interval ⊗ X) Y) ≫ eHomWhiskerRight SSet.{0}
          (productExponentialAdjunction.unit.app X) (R.obj Y))) = _
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  let u : X ⟶ R.obj (interval ⊗ X) := productExponentialAdjunction.unit.app X
  have hu' : u = (ihom.adjunction interval).unit.app X := by
    change (ihom.adjunction interval).unit.app X ≫ 𝟙 _ = _
    exact Category.comp_id _
  change uncurry (A := interval) (uncurry (A := X)
      ((constantFamily.app ((ihom (interval ⊗ X)).obj Y) ≫
        enrichedExpComparison R (interval ⊗ X) Y) ≫ (pre u).app (R.obj Y))) = _
  rw [hu']
  let A := interval ⊗ X
  let B := (ihom A).obj Y
  let k : X ⟶ R.obj A := (ihom.adjunction interval).unit.app X
  have hInner :
      uncurry (A := X) ((constantFamily.app B ≫ enrichedExpComparison R A Y) ≫
        (pre k).app (R.obj Y)) =
      (k ⊗ₘ constantFamily.app B) ≫ Functor.LaxMonoidal.μ R A B ≫
        R.map ((ihom.ev A).app Y) := by
    rw [uncurry_pre_app, uncurry_natural_left, uncurry_enrichedExpComparison, tensorHom_def_assoc]
  change uncurry (A := interval) (uncurry (A := X)
      ((constantFamily.app B ≫ enrichedExpComparison R A Y) ≫ (pre k).app (R.obj Y))) = _
  rw [hInner, ← Category.assoc, uncurry_natural_right, uncurry_product]
  have hu : uncurry k = 𝟙 (interval ⊗ X) := by
    exact ((ihom.adjunction interval).homEquiv X _).symm_apply_apply (𝟙 _)
  rw [hu, Category.comp_id]
  have hc : uncurry (constantFamily.app B) = snd interval B := uncurry_curry _
  rw [hc]
  congr 1

private theorem canonicalComparison_iso (X Y : SSet.{0}) :
    IsIso (enrichedAdjunctionHom productExponentialAdjunction X Y) := by
  rw [canonicalComparison_eq]
  exact (selfEnrichmentTensorIso interval X).app Y |>.isIso_hom

private local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev point : SSet.{0} := Δ[0]
private theorem product_mono {X Y : SSet.{0}} (f : X ⟶ Y) [Mono f] :
    Mono (L.map f) := by
  constructor
  intro W a b eq
  apply CartesianMonoidalCategory.hom_ext
  · have hh := congrArg (fun h ↦ h ≫ fst interval Y) eq
    change (a ≫ interval ◁ f) ≫ fst interval Y = (b ≫ interval ◁ f) ≫ fst interval Y at hh
    simpa only [Category.assoc, whiskerLeft_fst] using hh
  · apply (cancel_mono f).1
    have hh := congrArg (fun h ↦ h ≫ snd interval Y) eq
    change (a ≫ interval ◁ f) ≫ snd interval Y = (b ≫ interval ◁ f) ≫ snd interval Y at hh
    simpa only [Category.assoc, whiskerLeft_snd] using hh

private abbrev edgeEndpoint : point ⟶ interval := stdSimplex.δ (0 : Fin 2)

example : Mono (L.map edgeEndpoint) ∧ ¬ IsIso (L.map edgeEndpoint) := by
  have hm : Mono edgeEndpoint := inferInstance
  constructor
  · exact product_mono edgeEndpoint
  · intro h
    let q := snd interval interval
    let : Epi q := epi_of_epi_fac (lift_snd (𝟙 interval) (𝟙 interval))
    have he : Epi edgeEndpoint := by
      constructor
      intro Y f g w
      apply (cancel_epi q).1
      apply (cancel_epi (L.map edgeEndpoint)).1
      change interval ◁ edgeEndpoint ≫ snd interval interval ≫ f =
        interval ◁ edgeEndpoint ≫ snd interval interval ≫ g
      rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, w]
    let : IsIso edgeEndpoint := isIso_of_mono_of_epi _
    let π := stdSimplex.isTerminalObj₀.from interval
    have hπ : edgeEndpoint ≫ π = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    let : IsIso (edgeEndpoint ≫ π) := hπ.symm ▸ inferInstanceAs (IsIso (𝟙 point))
    let : IsIso π := IsIso.of_isIso_comp_left edgeEndpoint π
    have hδ : stdSimplex.δ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) :=
      (cancel_mono π).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h' := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) hδ
    rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h'
    exact (by decide : (1 : Fin 2) ≠ 0) h'

private theorem exponential_fibrant (Z : SSet.{0}) (hZ : IsFibrant Z) :
    IsFibrant (enrichedR.obj Z) := by
  let : Z.KanComplex := hZ
  change (R.obj Z).KanComplex
  infer_instance

private theorem product_cofibration ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y) (hf : cofibrations SSet.{0} f) :
    cofibrations SSet.{0} (L.map f) := by
  let : Mono f := hf
  exact product_mono f

private theorem product_weakEquivalence {X Y : SSet.{0}} (f : X ⟶ Y)
    (hf : weakEquivalences SSet.{0} f) : weakEquivalences SSet.{0} (L.map f) := by
  change simplicialGeometricWeakEquivalences (interval ◁ f)
  rw [← MonoidalCategory.id_tensorHom]
  exact simplicialGeometricWeakEquivalences_tensor _ f
    (MorphismProperty.id_mem _ _) hf

example : IsQuillenAdjunction productExponentialAdjunction :=
  ⟨product_cofibration, fun {_ _} f hf ↦ ⟨product_cofibration f hf.1, product_weakEquivalence f hf.2⟩⟩

example (T : SimplicialTensorCotensor (C := SSet.{0})) (hT : T.IsModelCompatible) :
    IsQuillenAdjunction productExponentialAdjunction :=
  (isQuillenAdjunction_iff_map_cofibrations_and_fibrant productExponentialAdjunction T T hT hT
    canonicalComparison_iso).2 ⟨product_cofibration, exponential_fibrant⟩

example :
    eHomWhiskerRight SSet.{0} (L.map edgeEndpoint) (R.obj interval) ≫
      enrichedAdjunctionHom productExponentialAdjunction point (R.obj interval) =
    enrichedAdjunctionHom productExponentialAdjunction interval (R.obj interval) ≫
      eHomWhiskerRight SSet.{0} edgeEndpoint (enrichedR.obj (R.obj interval)) :=
  enrichedAdjunctionHom_precomp productExponentialAdjunction edgeEndpoint (R.obj interval)

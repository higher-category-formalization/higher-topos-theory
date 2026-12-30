module

public import HigherToposTheory.Chapter1.KanComplexes
public import HigherToposTheory.Chapter1.NerveEnrichedCat
public import HigherToposTheory.Chapter1.Quasicategories
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Fibrant vs. locally quasicategorical simplicial categories

[HTT Remark 1.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36)
(printed p. 18) contrasts simplicial categories whose mapping simplicial sets are
quasicategories (`IsLocallyQuasicategorical`, which Lurie notes may be viewed informally
as a kind of `∞`-bicategory, an interpretation not used in HTT) with *fibrant*
simplicial categories (`IsFibrantSimplicialCategory`, whose mapping simplicial sets are
Kan complexes).

This module defines both predicates on arbitrary `SSet`-enriched categories, proves:
- every fibrant simplicial category is locally quasicategorical;
- every singular enrichment `singularEnrichment C` of a topological category is fibrant;
- the simplicial nerve of any small fibrant simplicial category is a quasicategory
  (Proposition 1.1.5.10);
- the nerve-enriched category of categories (`NerveEnrichedCat.enrichment`) is locally
  quasicategorical (`isLocallyQuasicategorical_nerveEnrichedCat`) but not fibrant
  (`not_isFibrantSimplicialCategory_nerveEnrichedCat`), and the same separation holds
  within `SmallSimplicialCategory.{u}` (`exists_locallyQuasicategorical_not_fibrant`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u v

namespace HigherToposTheory

/-- A simplicial category is *locally quasicategorical* when each mapping simplicial set
is an `∞`-category (quasicategory), as in HTT Remark 1.1.4.3. -/
def IsLocallyQuasicategorical (C : Type v) [EnrichedCategory SSet.{u} C] : Prop :=
  ∀ X Y : C, (X ⟶[SSet.{u}] Y).Quasicategory

/-- A simplicial category is *fibrant* when each mapping simplicial set is a Kan complex
(HTT Remark 1.1.4.3). -/
def IsFibrantSimplicialCategory (C : Type v) [EnrichedCategory SSet.{u} C] : Prop :=
  ∀ X Y : C, (X ⟶[SSet.{u}] Y).KanComplex

/-- Every fibrant simplicial category is locally quasicategorical. -/
theorem IsFibrantSimplicialCategory.isLocallyQuasicategorical {C : Type v}
    [EnrichedCategory SSet.{u} C] (h : IsFibrantSimplicialCategory.{u, v} C) :
    IsLocallyQuasicategorical.{u, v} C :=
  fun X Y ↦ letI : (X ⟶[SSet.{u}] Y).KanComplex := h X Y; inferInstance

/-- The singular enrichment of any topological category is a fibrant simplicial category. -/
theorem isFibrantSimplicialCategory_singularEnrichment (C : TopologicalCategory.{u, v}) :
    IsFibrantSimplicialCategory.{u, v} (singularEnrichment C) :=
  singularEnrichmentHom_kanComplex C

/-- The simplicial nerve of any small fibrant simplicial category is a quasicategory
(HTT Proposition 1.1.5.10). -/
theorem simplicialNerve_quasicategory_of_isFibrant (C : SmallSimplicialCategory.{u})
    (h : IsFibrantSimplicialCategory.{u, u} C) :
    (simplicialNerveFunctor.obj C).Quasicategory :=
  letI : ∀ X Y : ForgetEnrichment SSet.{u} C,
      (ForgetEnrichment.to SSet.{u} X ⟶[SSet.{u}] ForgetEnrichment.to SSet.{u} Y).KanComplex :=
    fun X Y ↦ h (ForgetEnrichment.to SSet.{u} X) (ForgetEnrichment.to SSet.{u} Y)
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _ this

/-- The nerve-enriched category of ordinary categories (`NerveEnrichedCat.enrichment`)
is locally quasicategorical: every mapping object `nerve (A ⥤ B)` is a quasicategory. -/
theorem isLocallyQuasicategorical_nerveEnrichedCat :
    @IsLocallyQuasicategorical.{u, u + 1} Cat.{u, u} NerveEnrichedCat.enrichment :=
  fun A B ↦ inferInstanceAs (nerve (A ⥤ B)).Quasicategory

/-- The nerve-enriched category of ordinary categories is not fibrant:
the outer horn `directedHorn : Λ[2, 0] ⟶ nerve (Fin 1 ⥤ Fin 2)` has no filler. -/
theorem not_isFibrantSimplicialCategory_nerveEnrichedCat :
    ¬ @IsFibrantSimplicialCategory.{0, 1} Cat.{0, 0} NerveEnrichedCat.enrichment := by
  intro h
  have hKan : (NerveEnrichedCat.enrichment.Hom (Cat.of (Fin 1)) (Cat.of (Fin 2))).KanComplex :=
    h (Cat.of (Fin 1)) (Cat.of (Fin 2))
  obtain ⟨φ, hφ⟩ := (kanComplex_iff_hornFilling _).1 hKan 1 0 NerveEnrichedCat.directedHorn
  exact NerveEnrichedCat.directedHorn_no_extension ⟨φ, hφ⟩

section SmallSeparation

/-- Objects of the two-object small nerve-enriched simplicial category (`Fin 1` and `Fin 2`). -/
structure NerveTwoCatObj : Type u where
  val : Bool

/-- The ordinary category attached to each object of `NerveTwoCatObj`. -/
def nerveTwoCatCat (x : NerveTwoCatObj.{u}) : Cat.{0, 0} :=
  if x.val then Cat.of (Fin 2) else Cat.of (Fin 1)

/-- `SSet.{u}`-enrichment on `NerveTwoCatObj.{u}` with mapping objects the universe-lifted
nerves of functor categories between `Fin 1` and `Fin 2`. -/
instance instEnrichedCategoryNerveTwoCatObj :
    EnrichedCategory SSet.{u} NerveTwoCatObj.{u} where
  Hom a b := SSet.uliftFunctor.{u, 0}.obj
    (NerveEnrichedCat.enrichment.Hom (nerveTwoCatCat a) (nerveTwoCatCat b))
  id a :=
    { app := fun n ↦ ↾fun _ ↦ ULift.up
        ((NerveEnrichedCat.enrichment.id (nerveTwoCatCat a)).app n PUnit.unit)
      naturality := fun _ _ _ ↦ rfl }
  comp a b c :=
    { app := fun n ↦ ↾fun z ↦ ULift.up
        ((NerveEnrichedCat.enrichment.comp (nerveTwoCatCat a)
          (nerveTwoCatCat b) (nerveTwoCatCat c)).app n (z.1.down, z.2.down))
      naturality := fun _ _ _ ↦ rfl }
  id_comp a b := by
    ext n z
    apply ULift.ext
    exact NerveEnrichedCat.pointwise_left z.down
  comp_id a b := by
    ext n z
    apply ULift.ext
    exact NerveEnrichedCat.pointwise_right z.down
  assoc a b c d := by
    ext n z
    apply ULift.ext
    exact NerveEnrichedCat.pointwise_assoc z.1.down z.2.1.down z.2.2.down

/-- The two-object small simplicial category on `{Fin 1, Fin 2}` with nerve-enriched homs
lifted to universe `u`. -/
def nerveEnrichedTwoCat : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} NerveTwoCatObj.{u}

private theorem ulift_quasicategory {K : SSet.{0}} [K.Quasicategory] :
    (SSet.uliftFunctor.{u, 0}.obj K).Quasicategory := by
  apply (quasicategory_iff_innerHornFilling _).2
  intro n i hi₀ hil f
  let liftHorn (m : SimplexCategoryᵒᵖ) (x : (Λ[n, i] : SSet.{0}).obj m) :
      (Λ[n, i] : SSet.{u}).obj m :=
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩
  let f₀ : (Λ[n, i] : SSet.{0}) ⟶ K :=
    { app := fun m ↦ ↾fun x ↦ (f.app m (liftHorn m x)).down
      naturality := fun {m k} α ↦ by
        ext x
        exact congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality α) (liftHorn m x)) }
  obtain ⟨g₀, hg₀⟩ := (quasicategory_iff_innerHornFilling K).1 inferInstance n i hi₀ hil f₀
  refine ⟨{ app := fun m ↦ ↾fun x ↦
              ULift.up (g₀.app m (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x)))
            naturality := fun {m k} α ↦ by
              ext x
              exact congrArg ULift.up
                (ConcreteCategory.congr_hom (g₀.naturality α)
                  (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x))) }, ?_⟩
  ext m x
  apply ULift.ext
  have hx : liftHorn m ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩ = x :=
    Subtype.ext (SSet.stdSimplex.objEquiv.symm_apply_apply x.1)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ m)
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩
  exact h.trans (congrArg (fun y ↦ (f.app m y).down) hx)

/-- `nerveEnrichedTwoCat` is locally quasicategorical in every universe `u`. -/
theorem isLocallyQuasicategorical_nerveEnrichedTwoCat :
    IsLocallyQuasicategorical.{u, u} nerveEnrichedTwoCat.{u} :=
  fun a b ↦ ulift_quasicategory.{u}
    (K := nerve (nerveTwoCatCat a ⥤ nerveTwoCatCat b))

/-- `nerveEnrichedTwoCat` is not a fibrant simplicial category in any universe `u`. -/
theorem not_isFibrantSimplicialCategory_nerveEnrichedTwoCat :
    ¬ IsFibrantSimplicialCategory.{u, u} nerveEnrichedTwoCat.{u} := by
  intro h
  have hKan : ((⟨false⟩ : nerveEnrichedTwoCat.{u}) ⟶[SSet.{u}]
      (⟨true⟩ : nerveEnrichedTwoCat.{u})).KanComplex :=
    h ⟨false⟩ ⟨true⟩
  let hornU : (Λ[2, 0] : SSet.{u}) ⟶
      ((⟨false⟩ : nerveEnrichedTwoCat.{u}) ⟶[SSet.{u}]
        (⟨true⟩ : nerveEnrichedTwoCat.{u})) :=
    { app := fun m ↦ ↾fun x ↦ ULift.up (NerveEnrichedCat.directedHorn.app m
        ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩)
      naturality := fun {m k} α ↦ by
        ext x
        exact congrArg ULift.up
          (ConcreteCategory.congr_hom (NerveEnrichedCat.directedHorn.naturality α)
            ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩) }
  obtain ⟨φU, hφU⟩ := (kanComplex_iff_hornFilling _).1 hKan 1 0 hornU
  let φ : (Δ[2] : SSet.{0}) ⟶ NerveEnrichedCat.enrichment.Hom (Cat.of (Fin 1)) (Cat.of (Fin 2)) :=
    { app := fun m ↦ ↾fun x ↦
        (φU.app m (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x))).down
      naturality := fun {m k} α ↦ by
        ext x
        exact congrArg ULift.down
          (ConcreteCategory.congr_hom (φU.naturality α)
            (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x))) }
  refine NerveEnrichedCat.directedHorn_no_extension ⟨φ, ?_⟩
  ext m x
  have h := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hφU m)
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩)
  exact h.trans (congrArg (NerveEnrichedCat.directedHorn.app m)
    (Subtype.ext (SSet.stdSimplex.objEquiv.symm_apply_apply x.1)))

/-- In every universe `u`, there is a small simplicial category that is locally
quasicategorical but not fibrant (HTT Remark 1.1.4.3). -/
theorem exists_locallyQuasicategorical_not_fibrant :
    ∃ C : SmallSimplicialCategory.{u},
      IsLocallyQuasicategorical.{u, u} C ∧ ¬ IsFibrantSimplicialCategory.{u, u} C :=
  ⟨nerveEnrichedTwoCat.{u}, isLocallyQuasicategorical_nerveEnrichedTwoCat.{u},
    not_isFibrantSimplicialCategory_nerveEnrichedTwoCat.{u}⟩

end SmallSeparation

end HigherToposTheory

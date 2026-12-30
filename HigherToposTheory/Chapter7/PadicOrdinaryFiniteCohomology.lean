module

public import HigherToposTheory.Chapter7.PadicCohomologyRefinement
public import HigherToposTheory.Chapter7.DiscreteCohomologyNaturality

/-!
# Ordinary cyclic stages for continuous p-adic cohomology

For small-universe discrete integral coefficients, the finite stages of the
continuous cohomology of the p-adic group can be compared, naturally in the
quotient level, with the genuine ordinary group cohomology of its finite cyclic
quotients. Their actual ordinary cohomology modules have the underlying
continuous cohomology module as filtered colimit. Vanishing of the latter is
equivalent to eventual vanishing of every ordinary finite-stage class.

This isolates the ordinary finite cyclic calculation needed for the upper bound
in HTT Warning 7.2.2.31 (April 2017, printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopRep HigherToposTheory.DiscreteGroupContinuousCohomology

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The actual ordinary representation of the finite cyclic quotient on the kernel-fixed
integral coefficient module. -/
abbrev ordinaryFiniteRep (A : TopRep.{0} ℤ (PG p)) (k : ℕ) :=
  ordinaryRep (finiteQuotientTopRep A k)

/-- The actual refinement map in ordinary group cohomology, induced by finite cyclic
reduction and the genuine coefficient inclusion. -/
abbrev ordinaryFiniteClassMap (A : TopRep.{0} ℤ (PG p)) {m n : ℕ} (h : m ≤ n) (d : ℕ) :=
  groupCohomology.map (finiteLevelReductionHom p h)
    (ordinaryIntertwiner (finiteLevelReductionContinuousHom p h) (finiteRefinementInclusion A h)) d

/-- The comparison of each actual continuous finite stage with its ordinary stage. -/
abbrev finiteStageComparison (A : TopRep.{0} ℤ (PG p)) (k d : ℕ) :=
  continuousOrdinaryCohomologyIso (finiteQuotientTopRep A k) d

/-- The comparison commutes with the genuine ordinary and continuous refinement maps. -/
@[reassoc]
theorem finiteStageComparison_natural (A : TopRep.{0} ℤ (PG p)) {m n : ℕ} (h : m ≤ n) (d : ℕ) :
    (forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map (finiteRefinementClassMap A h d) ≫ (finiteStageComparison A n d).hom =
      (finiteStageComparison A m d).hom ≫ ordinaryFiniteClassMap A h d :=
  continuousOrdinaryCohomologyIso_natural (finiteLevelReductionContinuousHom p h)
    (finiteRefinementInclusion A h) d

/-- The ordinary finite cyclic cohomology diagram, obtained by identifying each
continuous stage with its genuine ordinary cohomology module. -/
def ordinaryFiniteCohomologyDiagram (A : TopRep.{0} ℤ (PG p)) (d : ℕ) : ℕ ⥤ ModuleCat ℤ where
  obj k := groupCohomology (ordinaryFiniteRep A k) d
  map {i j} f := (finiteStageComparison A i d).inv ≫
    (forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map (finiteRefinementClassMap A (leOfHom f) d) ≫ (finiteStageComparison A j d).hom
  map_id k := by simp
  map_comp {i j k} f g := by
    rw [← finiteRefinementClassMap_comp A (leOfHom f) (leOfHom g) d]
    simp [Category.assoc]

/-- The maps of the ordinary diagram are the actual ordinary group cohomology maps,
by the comparison naturality square. -/
@[simp]
theorem ordinaryFiniteCohomologyDiagram_map (A : TopRep.{0} ℤ (PG p)) (d : ℕ)
    {m n : ℕ} (f : m ⟶ n) :
    (ordinaryFiniteCohomologyDiagram A d).map f = ordinaryFiniteClassMap A (leOfHom f) d := by
  change (finiteStageComparison A m d).inv ≫
    (forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map (finiteRefinementClassMap A (leOfHom f) d) ≫ _ = _
  rw [finiteStageComparison_natural, Iso.inv_hom_id_assoc]

/-- The actual finite-stage diagrams are naturally isomorphic after forgetting topology. -/
def finiteCohomologyDiagramComparison (A : TopRep.{0} ℤ (PG p)) (d : ℕ) :
    finiteCohomologyDiagram A d ⋙ (forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)) ≅ ordinaryFiniteCohomologyDiagram A d :=
  NatIso.ofComponents (fun k ↦ finiteStageComparison A k d) (fun f ↦ by
    change (forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map (finiteRefinementClassMap A (leOfHom f) d) ≫ _ =
      _ ≫ (ordinaryFiniteCohomologyDiagram A d).map f
    rw [ordinaryFiniteCohomologyDiagram_map]
    exact finiteStageComparison_natural A (leOfHom f) d)

/-- Inflation of an ordinary finite-stage class to the actual continuous cohomology
module via the inverse comparison and the original continuous inflation map. -/
abbrev ordinaryFiniteInflation (A : TopRep.{0} ℤ (PG p)) (k d : ℕ) :=
  (finiteStageComparison A k d).inv ≫ (forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map (finiteInflationClassMap A k d)

/-- The ordinary stage inflation cocone into the underlying continuous cohomology module. -/
def ordinaryFiniteCohomologyCocone (A : TopRep.{0} ℤ (PG p)) (d : ℕ) :
    Cocone (ordinaryFiniteCohomologyDiagram A d) :=
  (Cocone.precompose (finiteCohomologyDiagramComparison A d).inv).obj
    ((forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).mapCocone (finiteCohomologyCocone A d))

/-- The cocone legs are the genuine ordinary-stage inflation maps. -/
@[simp]
theorem ordinaryFiniteCohomologyCocone_ι_app (A : TopRep.{0} ℤ (PG p)) (k d : ℕ) :
    (ordinaryFiniteCohomologyCocone A d).ι.app k = ordinaryFiniteInflation A k d := rfl

/-- The actual ordinary finite-stage cohomology modules have the underlying continuous
cohomology module as their filtered colimit. -/
def isColimit_ordinaryFiniteCohomology (A : TopRep.{0} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) (d : ℕ) :
    IsColimit (ordinaryFiniteCohomologyCocone A d) :=
  (IsColimit.precomposeHomEquiv (finiteCohomologyDiagramComparison A d).symm _).symm
    (isColimit_finiteCohomologyModules A hA d)

/-- Every actual continuous cohomology class is obtained from an actual finite ordinary
cohomology class by the displayed inflation. -/
theorem exists_ordinaryFiniteInflation_class (A : TopRep.{0} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (d : ℕ) (x : continuousCohomology d A) :
    ∃ k : ℕ, ∃ z : groupCohomology (ordinaryFiniteRep A k) d, ordinaryFiniteInflation A k d z = x := by
  obtain ⟨k, z, hz⟩ := exists_finiteInflation_class A hA d x
  refine ⟨k, (finiteStageComparison A k d).hom z, ?_⟩
  change ((finiteStageComparison A k d).hom ≫ ordinaryFiniteInflation A k d) z = x
  rw [ordinaryFiniteInflation, Iso.hom_inv_id_assoc]
  exact hz

/-- Vanishing of an actual finite ordinary class after inflation is equivalent to
vanishing under some later genuine ordinary cohomology transition. -/
theorem ordinaryFiniteInflation_eq_zero_iff (A : TopRep.{0} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (k d : ℕ) (z : groupCohomology (ordinaryFiniteRep A k) d) :
    ordinaryFiniteInflation A k d z = 0 ↔
      ∃ l : ℕ, ∃ h : k ≤ l, ordinaryFiniteClassMap A h d z = 0 := by
  let x := (finiteStageComparison A k d).inv z
  have hx : (finiteStageComparison A k d).hom x = z := by
    change ((finiteStageComparison A k d).inv ≫ (finiteStageComparison A k d).hom) z = z
    rw [Iso.inv_hom_id]
    rfl
  constructor
  · intro hz
    obtain ⟨l, h, he⟩ := exists_refinement_zero_of_inflation_zero A hA k d x hz
    refine ⟨l, h, ?_⟩
    have hn := ConcreteCategory.congr_hom (finiteStageComparison_natural A h d) x
    change (finiteStageComparison A l d).hom (finiteRefinementClassMap A h d x) =
      ordinaryFiniteClassMap A h d ((finiteStageComparison A k d).hom x) at hn
    rw [he, hx, map_zero] at hn
    exact hn.symm
  · rintro ⟨l, h, hz⟩
    have hn := ConcreteCategory.congr_hom (finiteStageComparison_natural A h d) x
    change (finiteStageComparison A l d).hom (finiteRefinementClassMap A h d x) =
      ordinaryFiniteClassMap A h d ((finiteStageComparison A k d).hom x) at hn
    rw [hx, hz] at hn
    have he : finiteRefinementClassMap A h d x = 0 := by
      have hmono : Function.Injective (finiteStageComparison A l d).hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hmono
      rw [map_zero]
      exact hn
    have he' := ConcreteCategory.congr_hom (finiteRefinementClassMap_comp_inflation A h d) x
    change finiteInflationClassMap A l d (finiteRefinementClassMap A h d x) = _ at he'
    rw [he, map_zero] at he'
    exact he'.symm

/-- The precise eventual-vanishing criterion in actual ordinary finite cyclic group
cohomology for the underlying continuous integral cohomology group to vanish. -/
theorem continuousCohomology_subsingleton_iff_eventualOrdinary (A : TopRep.{0} ℤ (PG p))
    [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) (d : ℕ) :
    Subsingleton (continuousCohomology d A) ↔
      ∀ k (z : groupCohomology (ordinaryFiniteRep A k) d),
        ∃ l : ℕ, ∃ h : k ≤ l, ordinaryFiniteClassMap A h d z = 0 := by
  constructor
  · intro h k z
    exact (ordinaryFiniteInflation_eq_zero_iff A hA k d z).mp (h.elim _ _)
  · intro h
    have hzero (x : continuousCohomology d A) : x = 0 := by
      obtain ⟨k, z, rfl⟩ := exists_ordinaryFiniteInflation_class A hA d x
      exact (ordinaryFiniteInflation_eq_zero_iff A hA k d z).mpr (h k z)
    exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

end HigherToposTheory.WielandProfiniteSite

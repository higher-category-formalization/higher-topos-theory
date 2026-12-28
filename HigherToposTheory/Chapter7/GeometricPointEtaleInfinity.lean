module

public import HigherToposTheory.Chapter7.GeometricPointEtaleAffine
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
public import HigherToposTheory.Chapter6.OneTopoi
public import HigherToposTheory.Chapter7.NisnevichSmallSite
public import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
public import HigherToposTheory.Chapter7.PresheavesHypercomplete
public import Mathlib.CategoryTheory.Limits.Unit
public import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

/-! The actual small affine étale presentation and its hypercomplete point basis. -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

open LocalModelStructure OrdinarySiteInternalTruncation OrdinarySiteSheaves
open HomotopyCategorySheaves SiteSheaves

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

abbrev EtaleSheaves : SSet.{u + 1} :=
  (sheavesOnSite (nerveTopology (smallAffineEtaleTopology K))).toSSet

abbrev BasisSheaves : SSet.{u + 1} :=
  (sheavesOnSite (nerveTopology (topology K))).toSSet

private theorem ordinarySite_oneLocalic {C : Type u} [SmallCategory C] [HasFiniteLimits C]
    (J : GrothendieckTopology C) :
    IsLocalic.{u, u + 1} 1 (sheavesOnSite (nerveTopology J)).toSSet :=
  isLocalic_sheavesOnSite (isNCategory_one_nerve C)
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve _

private def ordinarySite_zero {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    (truncatedObjects 0 (sheavesOnSite (nerveTopology J)).toSSet : SSet.{u + 1}).HomotopyCategory ≌
      Sheaf J (Type u) :=
  internalOrdinarySiteEquivalence C J
    (NisnevichSmallSite.isSheafTopos_of_infinityGrothendieckTopology (nerveTopology J))

/-- The ordinary comparison induces an equivalence of the full space-valued sheaf theories
by the explicit comparison of their intrinsic 1-localic envelopes. -/
theorem exists_etaleSheavesEquiv :
    ∃ e : EtaleSheaves K ⟶ BasisSheaves K, categoricalEquivalences e := by
  let X := EtaleSheaves K
  let Y := BasisSheaves K
  let A := (truncatedObjects 0 X).toSSet
  let B := (truncatedObjects 0 Y).toSSet
  have hx : IsLocalic.{u, u + 1} 1 X := ordinarySite_oneLocalic (smallAffineEtaleTopology K)
  have hy : IsLocalic.{u, u + 1} 1 Y := ordinarySite_oneLocalic (topology K)
  have ha : IsNTopos.{u, u + 1} 1 A := hx.1.isNTopos_truncatedObjects 1
  have hb : IsNTopos.{u, u + 1} 1 B := hy.1.isNTopos_truncatedObjects 1
  let : A.Quasicategory := ha.quasicategory
  let : B.Quasicategory := hb.quasicategory
  let equiv : A.HomotopyCategory ≌ B.HomotopyCategory :=
    (ordinarySite_zero (smallAffineEtaleTopology K)).trans
      ((smallAffineToPointSheafEquiv K).trans (ordinarySite_zero (topology K)).symm)
  have : equiv.functor.IsEquivalence := inferInstance
  let bmap : B ⟶ nerve B.HomotopyCategory := nerveAdjunction.unit.app B
  have hbmap : categoricalEquivalences bmap := hb.categoricalEquivalences_nerveUnit
  obtain ⟨r, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse bmap).1 hbmap
  have hr : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨bmap, h₂, h₁⟩
  let e := nerveAdjunction.unit.app A ≫ nerveMap equiv.functor ≫ r
  have he : categoricalEquivalences e :=
    categoricalEquivalences.comp_mem _ _ ha.categoricalEquivalences_nerveUnit
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_nerveMap equiv.functor) hr)
  exact exists_categoricalEquivalences_of_isLocalic hx hy he

theorem basisSheaves_hypercomplete : hypercompletion (BasisSheaves K) = ⊤ := by
  have hJ : nerveTopology (topology K) = trivialInfinityGrothendieckTopology (nerve Chart.{u}) := by
    rw [topology_eq_bot K]
    change (infinityGrothendieckTopologyNerveEquiv Chart.{u}).symm ⊥ = _
    rw [← OrdinarySiteSheaves.topology_ordinary]
    apply InfinityGrothendieckTopology.ext
    intro c S
    let e := nerveOrdinaryEquivalence Chart.{u}
    let R := (sieveEquivObjectSieve c).symm S
    change R ∈ ordinaryTopologyOnHomotopy Chart.{u} ⊥ _ ↔ S = ⊤
    rw [show ordinaryTopologyOnHomotopy Chart.{u} ⊥ = e.functor.inducedTopology ⊥ from
      transportedTopology_eq_induced e ⊥, Functor.mem_inducedTopology_iff_of_isCoverDense]
    change R.functorPushforward e.functor = ⊤ ↔ S = ⊤
    have hR : R.functorPushforward e.functor = ⊤ ↔ R = ⊤ := by
      rw [← Sieve.id_mem_iff_eq_top, ← Sieve.id_mem_iff_eq_top, ← e.functor.map_id]
      exact Sieve.mem_functorPushforward_iff_of_full_of_faithful (F := e.functor) R _
    exact hR.trans (by
      change (sieveEquivObjectSieve c).symm S = ⊤ ↔ S = ⊤
      rw [← (sieveEquivObjectSieve c).symm.map_top, (sieveEquivObjectSieve c).symm.injective.eq_iff])
  change hypercompletion (sheavesOnSite (nerveTopology (topology K))).toSSet = ⊤
  rw [hJ]
  let i := (sheavesOnSite (trivialInfinityGrothendieckTopology (nerve Chart.{u}))).ι
  let : IsIso i := GrothendieckSiteSheaves.isIso_sheavesOnSite_trivial_ι
  let : (sheavesOnSite (trivialInfinityGrothendieckTopology (nerve Chart.{u}))).toSSet.Quasicategory :=
    (isInfinityTopos_sheavesOnSite _).quasicategory
  exact hypercompletion_eq_top_of_categoricalEquivalences (categoricalEquivalences.of_isIso i)
    (isInfinityTopos_of_iso_presheaves (Iso.refl _)) (hypercompletion_presheaves_eq_top _)

theorem etaleSheaves_hypercomplete : hypercompletion (EtaleSheaves K) = ⊤ := by
  obtain ⟨e, he⟩ := exists_etaleSheavesEquiv K
  let : (EtaleSheaves K).Quasicategory := (isInfinityTopos_sheavesOnSite _).quasicategory
  exact hypercompletion_eq_top_of_categoricalEquivalences he
    (isInfinityTopos_sheavesOnSite _) (basisSheaves_hypercomplete K)

/-- The chosen simplicial comparison of the two actual hypercomplete site models. -/
theorem exists_etaleHypercompletionEquiv :
    ∃ e : (hypercompletion (EtaleSheaves K)).toSSet ⟶ (hypercompletion (BasisSheaves K)).toSSet,
      categoricalEquivalences e := by
  obtain ⟨e, he⟩ := exists_etaleSheavesEquiv K
  rw [etaleSheaves_hypercomplete K, basisSheaves_hypercomplete K]
  refine ⟨(SSet.Subcomplex.topIso _).hom ≫ e ≫ (SSet.Subcomplex.topIso _).inv, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _))

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale

module

import HigherToposTheory.Chapter5.CompactlyGeneratedDuality

/-!
# Narrow-import surface and multi-step derivations for `CompactlyGeneratedDuality`

Regression test for `HigherToposTheory.Chapter5.CompactlyGeneratedDuality` (HTT Notation 5.5.7.7).
Verifies every public declaration from a narrow single-module import and derives multi-step
consequences in independent universe variables.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations
open scoped Simplicial

universe u w

namespace HigherToposTheory.Tests.CompactlyGeneratedDualityImports

#check @HigherToposTheory.quasicategory_catInfinitySubcategory
#check @HigherToposTheory.prRKappa_isSimplicialSubcategoryData
#check @HigherToposTheory.prRKappaSimplicial
#check @HigherToposTheory.prRKappaNerveIso
#check @HigherToposTheory.prRKappaNerveIso_hom_ι
#check @HigherToposTheory.quasicategory_prLKappa
#check @HigherToposTheory.quasicategory_largePrLKappa
#check @HigherToposTheory.quasicategory_prRKappa
#check @HigherToposTheory.quasicategory_largePrRKappa
#check @HigherToposTheory.prLKappa_isEdgeDetermined
#check @HigherToposTheory.prLKappa_le_prLAt
#check @HigherToposTheory.largePrLKappa_le_prL
#check @HigherToposTheory.largePrRKappa_le_prR
#check @HigherToposTheory.mem_prLKappa_zero_iff
#check @HigherToposTheory.mem_prLKappa_edgeEquiv_symm_iff
#check @HigherToposTheory.mem_prRKappa_zero_iff
#check @HigherToposTheory.mem_prRKappa_edgeEquiv_symm_iff
#check @HigherToposTheory.largeCatRexKappa
#check @HigherToposTheory.quasicategory_catRexKappa
#check @HigherToposTheory.quasicategory_largeCatRexKappa
#check @HigherToposTheory.essSmallCatSubcomplex
#check @HigherToposTheory.quasicategory_essSmallCatSubcomplex
#check @HigherToposTheory.essSmallCatRexKappa
#check @HigherToposTheory.quasicategory_essSmallCatRexKappa
#check @HigherToposTheory.essSmallCatRexKappa_eq_inf
#check @HigherToposTheory.uliftCatInfinityToLarge
#check @HigherToposTheory.uliftCatInfinityToEssSmallSubcomplex
#check @HigherToposTheory.uliftCatInfinityToEssSmallSubcomplex_comp_ι
#check @HigherToposTheory.categoricalEquivalences_uliftCatInfinityToEssSmallSubcomplex
#check @HigherToposTheory.uliftCatRexKappaEquivalence
#check @HigherToposTheory.uliftCatRexKappaEquivalence_comp_ι
#check @HigherToposTheory.categoricalEquivalences_uliftCatRexKappaEquivalence
#check @HigherToposTheory.IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa
#check @HigherToposTheory.mem_prLKappa_iff_exists_rightAdjoint_mem_prRKappa
#check @HigherToposTheory.mem_largePrLKappa_iff_exists_rightAdjoint_mem_largePrRKappa
#check @HigherToposTheory.mem_prRKappa_iff_exists_leftAdjoint_mem_prLKappa
#check @HigherToposTheory.mem_largePrRKappa_iff_exists_leftAdjoint_mem_largePrLKappa
#check @HigherToposTheory.ClassifiesLargeCartesianFibration.pullback_snd
#check @HigherToposTheory.ClassifiesLargeCartesianFibration.areEquivalentFunctors_edgePullback
#check @HigherToposTheory.ClassifiesLargeCocartesianFibration.pullback_snd
#check @HigherToposTheory.ClassifiesLargeCocartesianFibration.areEquivalentFunctors_edgePushforward
#check @HigherToposTheory.ClassifiesLargeCocartesianFibration.exists_lifted_fiber_equivalence
#check @HigherToposTheory.prLKappaDuality
#check @HigherToposTheory.prRKappaDuality
#check @HigherToposTheory.areHomotopic_prLKappaDuality_comp_prRKappaDuality
#check @HigherToposTheory.areHomotopic_prRKappaDuality_comp_prLKappaDuality
#check @HigherToposTheory.categoricalEquivalences_prLKappaDuality
#check @HigherToposTheory.categoricalEquivalences_prRKappaDuality
#check @HigherToposTheory.prLKappaDuality_edge_rightAdjoint_equivalent
#check @HigherToposTheory.prLToPrROp_edge_rightAdjoint_equivalent
#check @HigherToposTheory.prROpToPrL_edge_leftAdjoint_equivalent
#check @HigherToposTheory.prLToPrROp_vertex_categoricalEquivalence
#check @HigherToposTheory.mem_largePrLKappa_zero_iff_prLToPrROp
#check @HigherToposTheory.mem_largePrLKappa_one_iff_prLToPrROp
#check @HigherToposTheory.largePrLKappaDuality
#check @HigherToposTheory.largePrRKappaDuality
#check @HigherToposTheory.largePrLKappaDuality_comp_inclusion
#check @HigherToposTheory.largePrRKappaDuality_comp_inclusion
#check @HigherToposTheory.areHomotopic_largePrLKappaDuality_comp_largePrRKappaDuality
#check @HigherToposTheory.areHomotopic_largePrRKappaDuality_comp_largePrLKappaDuality
#check @HigherToposTheory.categoricalEquivalences_largePrLKappaDuality
#check @HigherToposTheory.categoricalEquivalences_largePrRKappaDuality

/-- Multi-step narrow-import derivation 1 (independent universes `u, w`):
given an edge `eK` of `prLKappa.{u, max (u + 1) w} κ` representing `F : C.1 ⟶ D.1` and a functor
`G' : D'.1 ⟶ C'.1` representing the opposite edge of `eK ≫ prLKappaDuality κ`, chaining
`mem_prLKappa_iff_exists_rightAdjoint_mem_prRKappa`,
`prLKappaDuality_edge_rightAdjoint_equivalent`, `quasicategory_prLKappa`,
`areHomotopic_prLKappaDuality_comp_prRKappaDuality`, and
`categoricalEquivalences_prLKappaDuality` produces a right adjoint `G` in `prRKappa κ` equivalent
to `G'` together with the round-trip homotopy on `eK`. -/
theorem restrictedDuality_rightAdjoint_and_roundTrip (κ : Cardinal.{u})
    (eK : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}))
    {C D C' D' : SmallQuasicategory.{max (u + 1) w}}
    {F : C.1 ⟶ D.1} {G' : D'.1 ⟶ C'.1}
    (hF : eK ≫ (prLKappa.{u, max (u + 1) w} κ).ι = catInfinityEdgeOf F)
    (hG' : (((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (eK ≫ prLKappaDuality.{u, w} κ)) ≫
      (opFunctorCompOpFunctorIso.app
        (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1})).hom) ≫
        (prRKappa.{u, max (u + 1) w} κ).ι = catInfinityEdgeOf G') :
    (∃ G : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G ∧
      SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈
        (prRKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) ∧
      AreEquivalentFunctors G' G) ∧
    AreHomotopic ((eK ≫ prLKappaDuality.{u, w} κ) ≫ prRKappaDuality.{u, w} κ) eK ∧
    SSet.categoricalEquivalences (prLKappaDuality.{u, w} κ) := by
  let : (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).Quasicategory :=
    quasicategory_prLKappa.{u, max (u + 1) w} κ
  have hMemF : SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈
      (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) := by
    change SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ _
    rw [← hF, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv eK).property
  obtain ⟨G, hAdj, hMemG⟩ :=
    (mem_prLKappa_iff_exists_rightAdjoint_mem_prRKappa.{u, w} κ F).1 hMemF
  have hEqG : AreEquivalentFunctors G' G :=
    prLKappaDuality_edge_rightAdjoint_equivalent.{u, w} κ eK hF hAdj hG'
  have hRound : AreHomotopic ((eK ≫ prLKappaDuality.{u, w} κ) ≫ prRKappaDuality.{u, w} κ) eK := by
    simpa only [Category.assoc, Category.comp_id] using
      (areHomotopic_prLKappaDuality_comp_prRKappaDuality.{u, w} κ).comp_left eK
  exact ⟨⟨G, hAdj, hMemG, hEqG⟩, hRound, categoricalEquivalences_prLKappaDuality.{u, w} κ⟩

/-- Multi-step narrow-import derivation 2:
chaining `uliftCatRexKappaEquivalence_comp_ι`, `uliftCatInfinityToEssSmallSubcomplex_comp_ι`,
`essSmallCatRexKappa_eq_inf`, `quasicategory_essSmallCatRexKappa`,
`categoricalEquivalences_uliftCatRexKappaEquivalence`, and
`categoricalEquivalences_uliftCatInfinityToEssSmallSubcomplex` shows that every lifted simplex of
`catRexKappa.{u, u} κ` maps under the categorical equivalence `uliftCatRexKappaEquivalence κ` into
both factors `largeCatRexKappa.{u} κ` and `essSmallCatSubcomplex.{u}` of the replete intersection,
compatibly with `uliftCatInfinityToEssSmallSubcomplex`. -/
theorem uliftCatRexKappa_lands_in_intersection_and_commutes (κ : Cardinal.{u})
    {n : SimplexCategory}
    (f : (stdSimplex.obj n : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (catRexKappa.{u, u} κ : SSet.{u + 1})) :
    (essSmallCatRexKappa.{u} κ : SSet.{u + 2}).Quasicategory ∧
    SSet.categoricalEquivalences (uliftCatRexKappaEquivalence.{u} κ) ∧
    SSet.categoricalEquivalences uliftCatInfinityToEssSmallSubcomplex.{u} ∧
    ((f ≫ uliftCatRexKappaEquivalence.{u} κ) ≫ (essSmallCatRexKappa.{u} κ).ι =
      (f ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (catRexKappa.{u, u} κ).ι ≫
        uliftCatInfinityToEssSmallSubcomplex.{u}) ≫ essSmallCatSubcomplex.{u}.ι) ∧
    SSet.yonedaEquiv ((f ≫ uliftCatRexKappaEquivalence.{u} κ) ≫ (essSmallCatRexKappa.{u} κ).ι) ∈
      (largeCatRexKappa.{u} κ).obj (op n) ∧
    SSet.yonedaEquiv ((f ≫ uliftCatRexKappaEquivalence.{u} κ) ≫ (essSmallCatRexKappa.{u} κ).ι) ∈
      essSmallCatSubcomplex.{u}.obj (op n) := by
  have hComm : (f ≫ uliftCatRexKappaEquivalence.{u} κ) ≫ (essSmallCatRexKappa.{u} κ).ι =
      (f ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (catRexKappa.{u, u} κ).ι ≫
        uliftCatInfinityToEssSmallSubcomplex.{u}) ≫ essSmallCatSubcomplex.{u}.ι := by
    rw [Category.assoc, uliftCatRexKappaEquivalence_comp_ι,
      ← uliftCatInfinityToEssSmallSubcomplex_comp_ι]
    simp only [Category.assoc]
  have hMem : SSet.yonedaEquiv
      ((f ≫ uliftCatRexKappaEquivalence.{u} κ) ≫ (essSmallCatRexKappa.{u} κ).ι) ∈
      (largeCatRexKappa.{u} κ ⊓ essSmallCatSubcomplex.{u}).obj (op n) := by
    rw [← essSmallCatRexKappa_eq_inf, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (f ≫ uliftCatRexKappaEquivalence.{u} κ)).property
  exact ⟨quasicategory_essSmallCatRexKappa.{u} κ,
    categoricalEquivalences_uliftCatRexKappaEquivalence.{u} κ,
    categoricalEquivalences_uliftCatInfinityToEssSmallSubcomplex.{u},
    hComm, hMem.1, hMem.2⟩

end HigherToposTheory.Tests.CompactlyGeneratedDualityImports

module

public import HigherToposTheory.Chapter7.PadicSheafContinuousCohomology
public import HigherToposTheory.Chapter7.SheafCohomologyInjectiveComparison
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Additive

/-!
# Natural comparison of sheaf and continuous p-adic cohomology

The actual underlying homogeneous cohomology of the abelian stalks is a
universal cohomological delta-functor on the ordinary abelian sheaf
category of the Wieland site. The existing universal comparison for
HTT Remark 7.2.2.17 lifts the native degree-zero comparison uniquely to
an all-degree natural comparison respecting the connecting maps. This
strengthens the ordinary-site cohomology calculation in HTT Warning
7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.SheafCohomologyInjectiveComparison.DeltaFunctor
open TopRep ContinuousCohomology HomologicalComplex

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The original degree-zero comparison is a natural isomorphism into the
actual underlying continuous cochain homology. -/
def wielandSheafH0CochainNatIso (p : ℕ) [Fact p.Prime] :
    (sheafCohomologyDeltaFunctor (wielandTopology p)).obj 0 ≅
      abelianStalkCochainCohomology p 0 :=
  NatIso.ofComponents (fun F => (wielandSheafH0CochainEquiv F).toAddCommGrpIso)
    (by
      intro F G f
      ext x
      exact wielandSheafH0CochainEquiv_natural f x)

/-- The actual forgetful functor of integral topological modules is additive. -/
instance discreteHomogeneousCochainsForget_additive :
    discreteHomogeneousCochainsForget.Additive where
  map_add := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The actual underlying continuous cochain homology of the abelian stalks,
equipped with its original native connecting homomorphisms, is a
cohomological delta-functor. -/
def wielandStalkCochainDeltaFunctor (p : ℕ) [Fact p.Prime] :
    DeltaFunctor (Sheaf (wielandTopology p) AddCommGrpCat.{0}) AddCommGrpCat.{0} where
  obj := abelianStalkCochainCohomology p
  additive n := by
    dsimp [abelianStalkCochainCohomology, abelianStalkCochains, underlyingDiscreteHomogeneousCochains]
    infer_instance
  δ n _ hS := AddCommGrpCat.ofHom (abelianStalkCochainConnecting hS n)
  δ_naturality n S T hS hT f := by
    exact (HomologicalComplex.HomologySequence.δ_naturality
      ((abelianStalkCochains p).mapShortComplex.map f)
      (abelianStalkHomogeneousCochains_shortExact S hS)
      (abelianStalkHomogeneousCochains_shortExact T hT) n (n + 1) rfl).symm
  mono_zero {S} hS := by
    let h := abelianStalkHomogeneousCochains_shortExact S hS
    have hm : Mono (((abelianStalkCochains p).map S.f).f 0) :=
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 h 0).mono_f
    change Mono (homologyMap ((abelianStalkCochains p).map S.f) 0)
    exact mono_of_mono_fac (CochainComplex.isoHomologyπ₀_inv_naturality ((abelianStalkCochains p).map S.f))
  g_comp_δ n S hS := (abelianStalkHomogeneousCochains_shortExact S hS).comp_δ n (n + 1) rfl
  δ_comp_f n S hS := (abelianStalkHomogeneousCochains_shortExact S hS).δ_comp n (n + 1) rfl
  exact_f_g n S hS := (abelianStalkHomogeneousCochains_shortExact S hS).homology_exact₂ n
  exact_g_δ n S hS := (abelianStalkHomogeneousCochains_shortExact S hS).homology_exact₃ n (n + 1) rfl
  exact_δ_f n S hS := (abelianStalkHomogeneousCochains_shortExact S hS).homology_exact₁ n (n + 1) rfl

/-- The actual continuous cochain delta-functor vanishes on original
injective abelian sheaves in every positive degree. -/
theorem wielandStalkCochainDeltaFunctor_vanishesOnInjectives (p : ℕ) [Fact p.Prime] :
    (wielandStalkCochainDeltaFunctor p).VanishesOnInjectives :=
  fun n F h => by
    let : Injective F := h
    exact abelianStalkCochainCohomology_succ_isZero_injective F n

/-- The actual continuous cochain comparison delta-functor is universal by
the existing injective-vanishing criterion. -/
theorem wielandStalkCochainDeltaFunctor_isUniversal (p : ℕ) [Fact p.Prime] :
    (wielandStalkCochainDeltaFunctor p).IsUniversal :=
  DeltaFunctor.isUniversal_of_vanishesOnInjectives
    (wielandStalkCochainDeltaFunctor_vanishesOnInjectives p)

/-- The natural isomorphism of genuine ordinary sheaf and continuous cochain
cohomological delta-functors, uniquely extending the original degree-zero
comparison and commuting with the native connecting maps. -/
def wielandSheafStalkDeltaFunctorIso (p : ℕ) [Fact p.Prime] :
    DeltaFunctorIso (sheafCohomologyDeltaFunctor (wielandTopology p)) (wielandStalkCochainDeltaFunctor p) :=
  uniqueIso_of_isUniversal (sheafCohomologyDeltaFunctor_isUniversal (wielandTopology p))
    (wielandStalkCochainDeltaFunctor_isUniversal p) (wielandSheafH0CochainNatIso p)

/-- The delta-functor comparison agrees with the original degree-zero comparison. -/
theorem wielandSheafStalkDeltaFunctorIso_zero (p : ℕ) [Fact p.Prime] :
    (wielandSheafStalkDeltaFunctorIso p).hom.app 0 =
      (wielandSheafH0CochainNatIso p).hom :=
  uniqueIso_of_isUniversal_hom_app_zero _ _ _

/-- The actual underlying continuous cohomology functor of discrete
coefficients, using native continuous cohomology and its native maps. -/
def discreteIntegralContinuousCohomologyFunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DiscreteIntegralRep p ⥤ AddCommGrpCat.{0} where
  obj A := discreteHomogeneousCochainsForget.obj (continuousCohomology n A.obj)
  map f := discreteHomogeneousCochainsForget.map
    (ContinuousCohomology.map (ContinuousMonoidHom.id (PG p)) f.hom n)
  map_id A := by
    change discreteHomogeneousCochainsForget.map
      (ContinuousCohomology.map (ContinuousMonoidHom.id (PG p)) (𝟙 A.obj) n) = _
    rw [ContinuousCohomology.map_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg discreteHomogeneousCochainsForget.map (ContinuousCohomology.map_comp
      (ContinuousMonoidHom.id (PG p)) (ContinuousMonoidHom.id (PG p)) f.hom g.hom n)

/-- The actual underlying continuous cohomology functor of the explicit
abelian stalk. -/
abbrev wielandStalkContinuousCohomologyFunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  abelianSheafToDiscreteIntegralRep p ⋙ discreteIntegralContinuousCohomologyFunctor p n

/-- Native continuous cohomology is naturally isomorphic after forgetting to
homology of its genuine underlying cochain complexes. -/
def wielandStalkContinuousCochainNatIso (p : ℕ) [Fact p.Prime] (n : ℕ) :
    wielandStalkContinuousCohomologyFunctor p n ≅ (wielandStalkCochainDeltaFunctor p).obj n :=
  NatIso.ofComponents (fun F => underlyingDiscreteContinuousCohomologyIso
    (abelianStalkDiscreteIntegralRep F) n) fun f =>
      underlyingDiscreteContinuousCohomologyIso_natural ((abelianSheafToDiscreteIntegralRep p).map f) n

/-- In every degree there is a natural isomorphism between actual ordinary
sheaf cohomology and the underlying original continuous cohomology of
the explicit abelian stalk. -/
def wielandSheafContinuousCohomologyNatIso (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Sheaf.functorH (wielandTopology p) n ≅ wielandStalkContinuousCohomologyFunctor p n :=
  (wielandSheafStalkDeltaFunctorIso p).degreeIso n ≪≫ (wielandStalkContinuousCochainNatIso p n).symm

/-- The genuine native continuous connecting morphism, transported from
the original homogeneous cochain short exact sequence to its original
continuous cohomology groups. -/
def wielandStalkContinuousConnecting (n : ℕ)
    {S : ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0})} (hS : S.ShortExact) :
    (wielandStalkContinuousCohomologyFunctor p n).obj S.X₃ ⟶
      (wielandStalkContinuousCohomologyFunctor p (n + 1)).obj S.X₁ :=
  (wielandStalkContinuousCochainNatIso p n).hom.app S.X₃ ≫
    (wielandStalkCochainDeltaFunctor p).δ n hS ≫
      (wielandStalkContinuousCochainNatIso p (n + 1)).inv.app S.X₁

set_option backward.isDefEq.respectTransparency false in
/-- The natural comparison to the original continuous cohomology commutes
with the connecting maps of the actual ordinary sheaf and continuous
homogeneous cochain sequences. -/
theorem wielandSheafContinuousCohomologyNatIso_comm_δ (n : ℕ)
    {S : ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0})} (hS : S.ShortExact) :
    (sheafCohomologyDeltaFunctor (wielandTopology p)).δ n hS ≫
        (wielandSheafContinuousCohomologyNatIso p (n + 1)).hom.app S.X₁ =
      (wielandSheafContinuousCohomologyNatIso p n).hom.app S.X₃ ≫
        wielandStalkContinuousConnecting n hS := by
  let E := wielandSheafStalkDeltaFunctorIso p
  let I := wielandStalkContinuousCochainNatIso p n
  let J := wielandStalkContinuousCochainNatIso p (n + 1)
  change (sheafCohomologyDeltaFunctor (wielandTopology p)).δ n hS ≫
      ((E.hom.app (n + 1)).app S.X₁ ≫ J.inv.app S.X₁) =
    ((E.hom.app n).app S.X₃ ≫ I.inv.app S.X₃) ≫
      I.hom.app S.X₃ ≫ (wielandStalkCochainDeltaFunctor p).δ n hS ≫ J.inv.app S.X₁
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% (E.hom.comm_δ n hS)]

end HigherToposTheory.WielandProfiniteSite

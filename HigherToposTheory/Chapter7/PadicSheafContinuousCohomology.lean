module

public import HigherToposTheory.Chapter7.PadicSheafInvariantResolution
public import HigherToposTheory.Chapter7.PadicExactHomogeneousCochains
public import HigherToposTheory.Chapter7.PadicInjectiveStalkAcyclicity
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Category.Grp.Zero

/-!
# Ordinary sheaf cohomology and continuous p-adic cohomology

For the ordinary Wieland site in HTT Warning 7.2.2.31 (April 2017, printed
p.736 / PDF p.754), the actual ordinary abelian sheaf cohomology agrees
with the native continuous cohomology of its abelian stalk. We use the
actual degree-zero comparison, native connecting homomorphisms on an
original injective presentation, and continuous acyclicity of injective
sheaf stalks to dimension shift in positive degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite CategoryTheory.Abelian
open TopRep ContRepresentation ContinuousCohomology HomologicalComplex

universe u v

namespace HigherToposTheory.WielandProfiniteSite

section ContinuousDegreeZero

variable {R : Type u} {G : Type v} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The native isomorphism from degree-zero cycles to the kernel of the
outgoing differential retains the original cocycle as its underlying value. -/
theorem continuousCocycles₀Iso_val (A : TopRep R G) (z : cocycles A 0) :
    ((cocycles₀Iso A).hom z).val = (A.homogeneousCochains.iCycles 0) z := by
  have hk := KernelFork.mapOfIsLimit_ι (KernelFork.ofι
    (A.homogeneousCochains.iCycles 0) (A.homogeneousCochains.iCycles_d 0 1))
    (TopModuleCat.isLimitKer ((A.homogeneousCochains).d 0 1)) (𝟙 _)
  exact ConcreteCategory.congr_hom hk z

/-- The native continuous H⁰ comparison evaluates any actual degree-zero
cocycle at the identity. -/
theorem continuousZeroIso_π_val (A : TopRep R G) (z : cocycles A 0) :
    ((ContinuousCohomology.zeroIso A).hom (ContinuousCohomology.π A 0 z)).val =
      ((A.homogeneousCochains.iCycles 0) z).val 1 := by
  have hz : A.homogeneousCochains.isoHomologyπ₀.inv (ContinuousCohomology.π A 0 z) = z :=
    ConcreteCategory.congr_hom A.homogeneousCochains.isoHomologyπ₀.hom_inv_id z
  simp only [ContinuousCohomology.zeroIso, Iso.trans_hom, Iso.symm_hom,
    ConcreteCategory.comp_apply, hz]
  change ((cocycles₀Iso A).hom z).val.val 1 = _
  rw [continuousCocycles₀Iso_val]

set_option backward.isDefEq.respectTransparency false in
/-- The native continuous H⁰ isomorphism is natural for coefficient morphisms. -/
theorem continuousZeroIso_natural {A B : TopRep R G} (f : A ⟶ B) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) f 0 ≫
      (ContinuousCohomology.zeroIso B).hom =
    (ContinuousCohomology.zeroIso A).hom ≫ (TopRep.invariantsFunctor R G).map f := by
  rw [← cancel_epi (ContinuousCohomology.π A 0), ← Category.assoc, ContinuousCohomology.π_map,
    Category.assoc]
  ext : 1
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  change ((ContinuousCohomology.zeroIso B).hom
      (ContinuousCohomology.π B 0 (cocyclesMap (ContinuousMonoidHom.id G) f 0 z))).val =
    f.hom ((ContinuousCohomology.zeroIso A).hom (ContinuousCohomology.π A 0 z)).val
  rw [continuousZeroIso_π_val, continuousZeroIso_π_val]
  have he := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (ContinuousMonoidHom.id G) f) 0) z
  change B.homogeneousCochains.iCycles 0 (cocyclesMap (ContinuousMonoidHom.id G) f 0 z) =
    (cochainsMap (ContinuousMonoidHom.id G) f).f 0 (A.homogeneousCochains.iCycles 0 z) at he
  rw [he]
  rfl

end ContinuousDegreeZero

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The actual underlying continuous cochain complex of the explicit abelian
stalk functor. -/
abbrev abelianStalkCochains (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ CochainComplex AddCommGrpCat.{0} ℕ :=
  abelianSheafToDiscreteIntegralRep p ⋙ underlyingDiscreteHomogeneousCochains p

/-- The actual cohomology of the underlying continuous cochain complex of a
stalk. -/
abbrev abelianStalkCochainCohomology (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  abelianStalkCochains p ⋙ homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n

/-- The actual degree-zero comparison to homology of the genuine underlying
continuous complex. -/
def wielandSheafH0CochainEquiv (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    Sheaf.H F 0 ≃+ (abelianStalkCochainCohomology p 0).obj F :=
  (wielandSheafH0ContinuousEquiv F).trans
    ((underlyingDiscreteContinuousCohomologyIso (abelianStalkDiscreteIntegralRep F) 0).addCommGroupIsoToAddEquiv)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual degree-zero comparison into the original
underlying continuous complexes. -/
theorem wielandSheafH0CochainEquiv_natural {F G : Sheaf (wielandTopology p) AddCommGrpCat.{0}}
    (f : F ⟶ G) (x : Sheaf.H F 0) :
    wielandSheafH0CochainEquiv G (Sheaf.H.map f 0 x) =
      (abelianStalkCochainCohomology p 0).map f (wielandSheafH0CochainEquiv F x) := by
  let e := globalSectionsAbelianStalkInvariantsIso p
  let t := (abelianSheafToDiscreteIntegralRep p).map f
  let hF : discreteHomogeneousCochainsForget.obj (continuousCohomology 0 (abelianStalkTopRep F)) ≅
      (abelianStalkCochainCohomology p 0).obj F :=
    underlyingDiscreteContinuousCohomologyIso (abelianStalkDiscreteIntegralRep F) 0
  let hG : discreteHomogeneousCochainsForget.obj (continuousCohomology 0 (abelianStalkTopRep G)) ≅
      (abelianStalkCochainCohomology p 0).obj G :=
    underlyingDiscreteContinuousCohomologyIso (abelianStalkDiscreteIntegralRep G) 0
  let iF : discreteHomogeneousCochainsForget.obj (continuousCohomology 0 (abelianStalkTopRep F)) ≅
      (abelianStalkInvariants p).obj F :=
    discreteHomogeneousCochainsForget.mapIso (ContinuousCohomology.zeroIso (abelianStalkTopRep F))
  let iG : discreteHomogeneousCochainsForget.obj (continuousCohomology 0 (abelianStalkTopRep G)) ≅
      (abelianStalkInvariants p).obj G :=
    discreteHomogeneousCochainsForget.mapIso (ContinuousCohomology.zeroIso (abelianStalkTopRep G))
  have h₁ := Sheaf.H.equiv₀_naturality (wielandLevelZeroIsTerminal p) f x
  let M := discreteHomogeneousCochainsForget.map
    (ContinuousCohomology.map (X := abelianStalkTopRep F) (Y := abelianStalkTopRep G)
      (ContinuousMonoidHom.id (PG p)) t.hom 0)
  have h₃ : M ≫ iG.hom = iF.hom ≫ (abelianStalkInvariants p).map f := by
    have h := congrArg (discreteHomogeneousCochainsForget.map) (continuousZeroIso_natural t.hom)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  have h₃' : (abelianStalkInvariants p).map f ≫ iG.inv = iF.inv ≫ M := by
    rw [← cancel_epi iF.hom, ← Category.assoc, ← h₃, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  have h₄ : M ≫ hG.hom = hF.hom ≫ (abelianStalkCochainCohomology p 0).map f :=
    underlyingDiscreteContinuousCohomologyIso_natural t 0
  have hn : (wielandAbelianGlobalSections p).map f ≫ (e.app G).hom ≫ iG.inv ≫ hG.hom =
      (e.app F).hom ≫ iF.inv ≫ hF.hom ≫ (abelianStalkCochainCohomology p 0).map f := by
    have he : (wielandAbelianGlobalSections p).map f ≫ (e.app G).hom =
        (e.app F).hom ≫ (abelianStalkInvariants p).map f := e.hom.naturality f
    rw [reassoc_of% he, reassoc_of% h₃', h₄]
  change hG.hom (iG.inv ((e.app G).hom (Sheaf.H.equiv₀ G (wielandLevelZeroIsTerminal p)
      (Sheaf.H.map f 0 x)))) =
    (abelianStalkCochainCohomology p 0).map f
      (hF.hom (iF.inv ((e.app F).hom (Sheaf.H.equiv₀ F (wielandLevelZeroIsTerminal p) x))))
  rw [← h₁]
  exact ConcreteCategory.congr_hom hn (Sheaf.H.equiv₀ F (wielandLevelZeroIsTerminal p) x)

section Connecting

variable {S : ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0})}
variable (hS : S.ShortExact)

/-- The native connecting homomorphism for the original ordinary sheaf Ext
groups, given by composition with the extension class. -/
abbrev wielandSheafConnecting (n : ℕ) :
    Sheaf.H S.X₃ n →+ Sheaf.H S.X₁ (n + 1) :=
  hS.extClass.postcomp (wielandOrdinaryCoefficient p) rfl

/-- The connecting homomorphism of the actual underlying continuous cochain
complexes, from the native short exact homology sequence. -/
abbrev abelianStalkCochainConnecting (n : ℕ) :
    (abelianStalkCochainCohomology p n).obj S.X₃ →+
      (abelianStalkCochainCohomology p (n + 1)).obj S.X₁ :=
  ((abelianStalkHomogeneousCochains_shortExact S hS).δ n (n + 1) rfl).hom

/-- Positive-degree actual sheaf cohomology of an injective sheaf vanishes. -/
theorem wielandSheafH_succ_subsingleton_injective
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) [Injective F] (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) :=
  Ext.subsingleton_of_injective (wielandOrdinaryCoefficient p) F n

/-- Positive-degree homology of the genuine underlying cochain complex of an
injective sheaf stalk is zero, by actual continuous acyclicity. -/
theorem abelianStalkCochainCohomology_succ_isZero_injective
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) [Injective F] (n : ℕ) :
    IsZero ((abelianStalkCochainCohomology p (n + 1)).obj F) := by
  let : Subsingleton (continuousCohomology (n + 1) (abelianStalkTopRep F)) :=
    stalk_continuousCohomology_succ_subsingleton F n
  apply AddCommGrpCat.isZero_iff_subsingleton.2
  let e : continuousCohomology (n + 1) (abelianStalkTopRep F) ≃+
      (abelianStalkCochainCohomology p (n + 1)).obj F :=
    (underlyingDiscreteContinuousCohomologyIso (abelianStalkDiscreteIntegralRep F) (n + 1)).addCommGroupIsoToAddEquiv
  exact ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩

/-- For an injective middle sheaf the native Ext connecting homomorphism is
surjective in each nonnegative source degree. -/
theorem wielandSheafConnecting_surjective [Injective S.X₂] (n : ℕ) :
    Function.Surjective (wielandSheafConnecting hS n) := by
  intro x
  let := wielandSheafH_succ_subsingleton_injective S.X₂ n
  exact Ext.covariant_sequence_exact₁ (wielandOrdinaryCoefficient p) hS x
    (Subsingleton.elim _ _) rfl

/-- The actual native continuous cochain connecting homomorphism is also
surjective when the middle sheaf is injective. -/
theorem abelianStalkCochainConnecting_surjective [Injective S.X₂] (n : ℕ) :
    Function.Surjective (abelianStalkCochainConnecting hS n) := by
  have he := (abelianStalkHomogeneousCochains_shortExact S hS).epi_δ n (n + 1) rfl
    (abelianStalkCochainCohomology_succ_isZero_injective S.X₂ n)
  exact (AddCommGrpCat.epi_iff_surjective _).1 he

/-- In strictly positive source degree the native Ext connecting homomorphism
is bijective when the middle sheaf is injective. -/
def wielandSheafConnectingSuccEquiv [Injective S.X₂] (n : ℕ) :
    Sheaf.H S.X₃ (n + 1) ≃+ Sheaf.H S.X₁ (n + 2) :=
  AddEquiv.ofBijective (wielandSheafConnecting hS (n + 1))
    ⟨by
      intro x y h
      have hz : wielandSheafConnecting hS (n + 1) (x - y) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨z, he⟩ := Ext.covariant_sequence_exact₃ (wielandOrdinaryCoefficient p) hS
        (x - y) rfl hz
      let := wielandSheafH_succ_subsingleton_injective S.X₂ n
      have hz' : z = 0 := Subsingleton.elim _ _
      rw [hz', Ext.zero_comp] at he
      exact sub_eq_zero.mp he.symm,
      wielandSheafConnecting_surjective hS (n + 1)⟩

/-- In strictly positive source degree the native continuous-cochain
connecting homomorphism is an additive equivalence for an injective middle
sheaf, by the actual short exact homology sequence. -/
def abelianStalkCochainConnectingSuccEquiv [Injective S.X₂] (n : ℕ) :
    (abelianStalkCochainCohomology p (n + 1)).obj S.X₃ ≃+
      (abelianStalkCochainCohomology p (n + 2)).obj S.X₁ :=
  ((abelianStalkHomogeneousCochains_shortExact S hS).δIso (n + 1) (n + 2) rfl
    (abelianStalkCochainCohomology_succ_isZero_injective S.X₂ n)
    (abelianStalkCochainCohomology_succ_isZero_injective S.X₂ (n + 1))).addCommGroupIsoToAddEquiv

/-- For injective middle coefficient, the two degree-one connecting maps
have the same kernel after comparison of degree zero. -/
theorem wielandSheafConnecting₀_ker_eq [Injective S.X₂] :
    (wielandSheafConnecting hS 0).ker =
      ((abelianStalkCochainConnecting hS 0).comp (wielandSheafH0CochainEquiv S.X₃).toAddMonoidHom).ker := by
  ext x
  change wielandSheafConnecting hS 0 x = 0 ↔
    abelianStalkCochainConnecting hS 0 (wielandSheafH0CochainEquiv S.X₃ x) = 0
  have hExact := (ShortComplex.ab_exact_iff _).1
    ((abelianStalkHomogeneousCochains_shortExact S hS).homology_exact₃ 0 1 rfl)
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (wielandOrdinaryCoefficient p) hS x rfl hx
    change Sheaf.H.map S.g 0 y = x at hy
    rw [← hy, wielandSheafH0CochainEquiv_natural]
    exact ConcreteCategory.congr_hom
      ((abelianStalkHomogeneousCochains_shortExact S hS).comp_δ 0 1 rfl)
      (wielandSheafH0CochainEquiv S.X₂ y)
  · intro hx
    obtain ⟨y, hy⟩ := hExact _ hx
    change (abelianStalkCochainCohomology p 0).map S.g y =
      wielandSheafH0CochainEquiv S.X₃ x at hy
    let z := (wielandSheafH0CochainEquiv S.X₂).symm y
    have hz : Sheaf.H.map S.g 0 z = x := by
      apply (wielandSheafH0CochainEquiv S.X₃).injective
      rw [wielandSheafH0CochainEquiv_natural]
      change (abelianStalkCochainCohomology p 0).map S.g
        (wielandSheafH0CochainEquiv S.X₂ ((wielandSheafH0CochainEquiv S.X₂).symm y)) = _
      rw [AddEquiv.apply_symm_apply]
      exact hy
    rw [← hz]
    change (z.comp (Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

/-- The two degree-one cohomology groups are quotients of the identified
degree-zero groups by the same kernel, using the genuine connecting maps. -/
def wielandSheafH1CochainEquivOfShortExact [Injective S.X₂] :
    Sheaf.H S.X₁ 1 ≃+ (abelianStalkCochainCohomology p 1).obj S.X₁ := by
  let f := wielandSheafConnecting hS 0
  let g := (abelianStalkCochainConnecting hS 0).comp (wielandSheafH0CochainEquiv S.X₃).toAddMonoidHom
  have hf : Function.Surjective f := wielandSheafConnecting_surjective hS 0
  have hg : Function.Surjective g :=
    (abelianStalkCochainConnecting_surjective hS 0).comp (wielandSheafH0CochainEquiv S.X₃).surjective
  exact (QuotientAddGroup.liftEquiv f.ker hf rfl).symm.trans
    (QuotientAddGroup.liftEquiv f.ker hg (wielandSheafConnecting₀_ker_eq hS))

end Connecting

/-- The original short exact sequence given by the stock injective presentation
of an actual abelian sheaf. -/
abbrev wielandInjectivePresentationSequence (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0}) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

/-- The original injective-presentation sequence is short exact. -/
theorem wielandInjectivePresentationSequence_shortExact
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    (wielandInjectivePresentationSequence F).ShortExact where
  exact := ShortComplex.exact_cokernel _

/-- Actual ordinary sheaf cohomology agrees with homology of the original
underlying continuous cochain complex in every degree, by dimension shifting
along stock injective presentations. -/
def wielandSheafCochainCohomologyEquiv
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) (n : ℕ) :
    Sheaf.H F n ≃+ (abelianStalkCochainCohomology p n).obj F := by
  induction n generalizing F with
  | zero => exact wielandSheafH0CochainEquiv F
  | succ n ih =>
    let S := wielandInjectivePresentationSequence F
    have hS := wielandInjectivePresentationSequence_shortExact F
    let : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    cases n with
    | zero => exact wielandSheafH1CochainEquivOfShortExact hS
    | succ m =>
      exact (wielandSheafConnectingSuccEquiv hS m).symm.trans
        ((ih S.X₃).trans (abelianStalkCochainConnectingSuccEquiv hS m))

/-- In every nonnegative degree, actual ordinary sheaf cohomology is additively
equivalent to actual Mathlib continuous cohomology of its explicit abelian
stalk coefficient. -/
def wielandSheafContinuousCohomologyEquiv
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) (n : ℕ) :
    Sheaf.H F n ≃+ continuousCohomology n (abelianStalkTopRep F) :=
  (wielandSheafCochainCohomologyEquiv F n).trans
    ((underlyingDiscreteContinuousCohomologyIso (abelianStalkDiscreteIntegralRep F) n).symm.addCommGroupIsoToAddEquiv)

/-- Applying the all-degree comparison to the actual fixed-point sheaf of a
discrete coefficient recovers the native continuous cohomology of that
original coefficient, via the unit of the actual abelian-sheaf equivalence. -/
def discreteIntegralSheafContinuousCohomologyEquiv (A : DiscreteIntegralRep p) (n : ℕ) :
    Sheaf.H ((discreteIntegralToAbelianSheaf p).obj A) n ≃+ continuousCohomology n A.obj := by
  let F := (discreteIntegralToAbelianSheaf p).obj A
  let B := abelianStalkDiscreteIntegralRep F
  let u : A ≅ B := (discreteIntegralRepEquivAbelianSheaf p).unitIso.app A
  let e := (underlyingDiscreteContinuousCohomologyIso A n) ≪≫
    (homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n).mapIso
      ((underlyingDiscreteHomogeneousCochains p).mapIso u) ≪≫
    (underlyingDiscreteContinuousCohomologyIso B n).symm
  exact (wielandSheafContinuousCohomologyEquiv F n).trans e.symm.addCommGroupIsoToAddEquiv

end HigherToposTheory.WielandProfiniteSite

module

public import HigherToposTheory.Chapter7.PadicExactCoinduction
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exactness of the native p-adic continuous cochain functor

The original Mathlib resolution stays in the discrete integral coefficient
category. Its coinduced invariant groups identify naturally with the
underlying groups of the preceding resolution terms. The genuine
homogeneous cochain functor, after forgetting topology, therefore sends an
underlying short exact coefficient sequence to a short exact sequence of
complexes. This is a prerequisite for the comparison in HTT Warning
7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation ContinuousCohomology
open HomologicalComplex

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The original resolution terms retain the discrete coefficient property. -/
theorem discreteResolutionProperty (A : DiscreteIntegralRep p) (n : ℕ) :
    discreteIntegralRepProperty p (resolutionX A.obj n) := by
  induction n with
  | zero => exact A.property
  | succ n ih => exact discreteIntegralCoind_property ⟨_, ih⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original Mathlib resolution term with its genuine native coefficient map. -/
def discreteResolutionTerm (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DiscreteIntegralRep p ⥤ DiscreteIntegralRep p where
  obj A := ⟨resolutionX A.obj n, discreteResolutionProperty A n⟩
  map f := ObjectProperty.homMk (resolutionMap (ContinuousMonoidHom.id (PG p)) f.hom n)
  map_id A := by
    apply ObjectProperty.hom_ext
    exact resolutionMap_id A.obj n
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact resolutionMap_comp (ContinuousMonoidHom.id (PG p)) (ContinuousMonoidHom.id (PG p))
      f.hom g.hom n

set_option backward.isDefEq.respectTransparency false in
/-- The actual degree-zero resolution functor is the identity. -/
theorem discreteResolutionTerm_zero (p : ℕ) [Fact p.Prime] :
    discreteResolutionTerm p 0 = 𝟭 _ := by
  apply CategoryTheory.Functor.ext (fun A => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The actual successor resolution functor is coinduction of the original
previous term, with the native resolution map. -/
theorem discreteResolutionTerm_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    discreteResolutionTerm p (n + 1) = discreteResolutionTerm p n ⋙ discreteIntegralCoind₁ p := by
  apply CategoryTheory.Functor.ext (fun A => rfl)

instance discreteResolutionTerm_additive (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (discreteResolutionTerm p n).Additive := by
  induction n with
  | zero => rw [discreteResolutionTerm_zero]; infer_instance
  | succ n ih => rw [discreteResolutionTerm_succ]; infer_instance

/-- Every genuine resolution term preserves short exactness of the
original underlying coefficient groups. -/
theorem discreteResolutionTerm_underlying_shortExact
    (S : ShortComplex (DiscreteIntegralRep p))
    (hS : (S.map (discreteIntegralUnderlyingAbelian p)).ShortExact) (n : ℕ) :
    (S.map (discreteResolutionTerm p n ⋙ discreteIntegralUnderlyingAbelian p)).ShortExact := by
  induction n with
  | zero =>
    exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso (Functor.isoWhiskerRight
      (eqToIso (discreteResolutionTerm_zero p)) (discreteIntegralUnderlyingAbelian p)))).2 (by
        change (S.map (discreteIntegralUnderlyingAbelian p)).ShortExact
        exact hS)
  | succ n ih =>
    apply (ShortComplex.shortExact_iff_of_iso (S.mapNatIso (Functor.isoWhiskerRight
      (eqToIso (discreteResolutionTerm_succ p n)) (discreteIntegralUnderlyingAbelian p)))).2
    exact discreteIntegralCoind₁_underlying_shortExact (S.map (discreteResolutionTerm p n)) ih

/-- The genuine Mathlib homogeneous cochains with their original differentials
and actual native maps for the identity group homomorphism. -/
def discreteHomogeneousCochains (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ⥤ CochainComplex (TopModuleCat.{0} ℤ) ℕ where
  obj A := homogeneousCochains A.obj
  map f := cochainsMap (ContinuousMonoidHom.id (PG p)) f.hom
  map_id A := cochainsMap_id A.obj
  map_comp f g := cochainsMap_comp (ContinuousMonoidHom.id (PG p)) (ContinuousMonoidHom.id (PG p))
    f.hom g.hom

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the native homogeneous cochain functor in degree `n` is the
invariant functor of the genuine resolution term in degree `n+1`. -/
theorem discreteHomogeneousCochains_eval (p : ℕ) [Fact p.Prime] (n : ℕ) :
    discreteHomogeneousCochains p ⋙ eval (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) n =
      discreteResolutionTerm p (n + 1) ⋙ (discreteIntegralRepProperty p).ι ⋙
        TopRep.invariantsFunctor ℤ (PG p) := by
  apply CategoryTheory.Functor.ext (fun A => rfl)

instance discreteHomogeneousCochains_additive (p : ℕ) [Fact p.Prime] :
    (discreteHomogeneousCochains p).Additive where
  map_add {A B} f g := by
    ext n : 1
    change ((discreteHomogeneousCochains p ⋙ eval (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map (f + g)) =
      ((discreteHomogeneousCochains p ⋙ eval (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map f) +
        ((discreteHomogeneousCochains p ⋙ eval (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map g)
    let : (discreteHomogeneousCochains p ⋙ eval (TopModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).Additive := by
      rw [discreteHomogeneousCochains_eval]
      infer_instance
    exact Functor.map_add _

/-- Forget topology and scalar structure on integral topological modules. -/
abbrev discreteHomogeneousCochainsForget : TopModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}

/-- The actual homogeneous cochains with their topology and module structure
forgotten to abelian groups. -/
abbrev underlyingDiscreteHomogeneousCochains (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ⥤ CochainComplex AddCommGrpCat.{0} ℕ :=
  discreteHomogeneousCochains p ⋙ discreteHomogeneousCochainsForget.mapHomologicalComplex (ComplexShape.up ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- Actual underlying cochains in degree `n` identify naturally with the
underlying coefficient groups of the preceding original resolution term. -/
def underlyingDiscreteHomogeneousCochainsEvalIso (p : ℕ) [Fact p.Prime] (n : ℕ) :
    underlyingDiscreteHomogeneousCochains p ⋙ eval AddCommGrpCat.{0} (ComplexShape.up ℕ) n ≅
      discreteResolutionTerm p n ⋙ discreteIntegralUnderlyingAbelian p :=
  NatIso.ofComponents (fun A =>
    (discreteIntegralCoindInvariantEvaluation ((discreteResolutionTerm p n).obj A)).toAddCommGrpIso)
    (by
      intro A B f
      ext x
      rfl)

/-- The actual underlying homogeneous cochain complexes of a short exact
underlying coefficient sequence form a short exact sequence. -/
theorem underlyingDiscreteHomogeneousCochains_shortExact
    (S : ShortComplex (DiscreteIntegralRep p))
    (hS : (S.map (discreteIntegralUnderlyingAbelian p)).ShortExact) :
    (S.map (underlyingDiscreteHomogeneousCochains p)).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  exact (ShortComplex.shortExact_iff_of_iso
    (S.mapNatIso (underlyingDiscreteHomogeneousCochainsEvalIso p n))).2
    (discreteResolutionTerm_underlying_shortExact S hS n)

/-- The underlying original homogeneous cochains of the stalks of any short
exact abelian sheaf sequence are a genuine short exact sequence of complexes. -/
theorem abelianStalkHomogeneousCochains_shortExact
    (S : ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0})) (hS : S.ShortExact) :
    (S.map (abelianSheafToDiscreteIntegralRep p ⋙ underlyingDiscreteHomogeneousCochains p)).ShortExact :=
  underlyingDiscreteHomogeneousCochains_shortExact (S.map (abelianSheafToDiscreteIntegralRep p))
    (abelianStalkUnderlyingAbelian_map_shortExact S hS)

/-- The actual original continuous cohomology with topology forgotten agrees
with homology of the original underlying homogeneous cochains. -/
def underlyingDiscreteContinuousCohomologyIso (A : DiscreteIntegralRep p) (n : ℕ) :
    discreteHomogeneousCochainsForget.obj (continuousCohomology n A.obj) ≅
      ((underlyingDiscreteHomogeneousCochains p).obj A).homology n :=
  ((A.obj.homogeneousCochains.sc n).mapHomologyIso discreteHomogeneousCochainsForget).symm

/-- The cohomology comparison is natural for the actual native maps of
continuous cohomology with the group fixed. -/
@[reassoc]
theorem underlyingDiscreteContinuousCohomologyIso_natural {A B : DiscreteIntegralRep p}
    (f : A ⟶ B) (n : ℕ) :
    discreteHomogeneousCochainsForget.map (ContinuousCohomology.map (ContinuousMonoidHom.id (PG p)) f.hom n) ≫
      (underlyingDiscreteContinuousCohomologyIso B n).hom =
    (underlyingDiscreteContinuousCohomologyIso A n).hom ≫
      homologyMap ((underlyingDiscreteHomogeneousCochains p).map f) n :=
  ShortComplex.mapHomologyIso_inv_naturality _ _

end HigherToposTheory.WielandProfiniteSite

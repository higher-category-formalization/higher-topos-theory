module

public import HigherToposTheory.Chapter7.PadicAbelianStalk
public import HigherToposTheory.Chapter7.ResolutionGlobalSectionCohomology
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# The invariant complex of an abelian sheaf resolution

Global sections on the ordinary Wieland site are the invariants of the
explicit abelian stalk representation. Hence actual ordinary sheaf
cohomology is computed by the invariant complex of any original injective
resolution. In degree zero this already agrees with the native continuous
cohomology of the stalk coefficient. This is a comparison prerequisite for
HTT Warning 7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopRep ContRepresentation
open HigherToposTheory.ResolutionGlobalSections

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The level-zero quotient is terminal in the original ordinary site. -/
def wielandLevelZeroIsTerminal (p : ℕ) [Fact p.Prime] :
    IsTerminal (⟨0⟩ : WielandObj p) :=
  IsTerminal.ofUniqueHom (fun U => proj (Nat.zero_le U.level)) fun U f => by
    apply hom_ext_zero
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

/-- The native kernel-fixed submodule at level zero equals the full invariant
submodule, since the quotient at zero has order one. -/
theorem kernelFixedSubmodule_zero_eq_invariants (A : TopRep.{0} ℤ (PG p)) :
    let _ : Module ℤ A := A.hV2
    kernelFixedSubmodule A 0 = A.ρ.invariants := by
  dsimp only
  let : Module ℤ A := A.hV2
  apply Submodule.ext
  intro x
  rw [mem_kernelFixedSubmodule_iff]
  constructor
  · intro hx
    change ∀ g : PG p, A.ρ g x = x
    intro g
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact hx g.toAdd (Subsingleton.elim _ _)
  · intro hx g _
    exact hx (Multiplicative.ofAdd g)

/-- Actual ordinary global sections, i.e. evaluation at the terminal level. -/
abbrev wielandAbelianGlobalSections (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  (sheafSections (wielandTopology p) AddCommGrpCat.{0}).obj (op ⟨0⟩)

instance wielandAbelianGlobalSections_additive (p : ℕ) [Fact p.Prime] :
    (wielandAbelianGlobalSections p).Additive where
  map_add := rfl

/-- The underlying abelian group of a native topological integral module. -/
abbrev underlyingIntegralAbelian : TopModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) ⋙
    forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}

/-- The actual native invariant functor on the discrete integral coefficient
category, viewed in abelian groups. -/
abbrev discreteIntegralInvariants (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ⥤ AddCommGrpCat.{0} :=
  (discreteIntegralRepProperty p).ι ⋙ TopRep.invariantsFunctor ℤ (PG p) ⋙ underlyingIntegralAbelian

set_option backward.isDefEq.respectTransparency false in
/-- Global sections of the actual fixed-point abelian sheaf are naturally
the original invariant submodule. -/
def discreteIntegralGlobalSectionsIso (p : ℕ) [Fact p.Prime] :
    discreteIntegralToAbelianSheaf p ⋙ wielandAbelianGlobalSections p ≅
      discreteIntegralInvariants p :=
  NatIso.ofComponents (fun A => by
    let : Module ℤ A.obj := A.obj.hV2
    let : Module ℤ (kernelFixedSubmodule A.obj 0) := (kernelFixedSubmodule A.obj 0).module
    let : Module ℤ A.obj.ρ.invariants := A.obj.ρ.invariants.module
    exact (LinearEquiv.ofEq _ _ (kernelFixedSubmodule_zero_eq_invariants A.obj)).toAddEquiv.toAddCommGrpIso) (by
      intro A B f
      ext x
      apply Subtype.ext
      rfl)

/-- The invariant groups of the actual abelian stalks. -/
abbrev abelianStalkInvariants (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  abelianSheafToDiscreteIntegralRep p ⋙ discreteIntegralInvariants p

/-- Global sections of an arbitrary abelian sheaf correspond naturally to the
invariants of its actual abelian stalk. -/
def globalSectionsAbelianStalkInvariantsIso (p : ℕ) [Fact p.Prime] :
    wielandAbelianGlobalSections p ≅ abelianStalkInvariants p :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (discreteIntegralRepEquivAbelianSheaf p).counitIso.symm
      (wielandAbelianGlobalSections p) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (abelianSheafToDiscreteIntegralRep p)
      (discreteIntegralGlobalSectionsIso p)

instance abelianStalkInvariants_additive (p : ℕ) [Fact p.Prime] :
    (abelianStalkInvariants p).Additive :=
  Functor.additive_of_iso (globalSectionsAbelianStalkInvariantsIso p)

/-- The actual constant integral coefficient in the native definition of
ordinary sheaf cohomology. -/
abbrev wielandOrdinaryCoefficient (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} :=
  (constantSheaf (wielandTopology p) AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))

/-- The Hom groups from the native constant integer coefficient to an abelian
sheaf naturally identify with its actual ordinary global sections. -/
def wielandOrdinaryEvaluation (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    (wielandOrdinaryCoefficient p ⟶ F) ≃+ (wielandAbelianGlobalSections p).obj F :=
  ((constantSheafAdj (wielandTopology p) AddCommGrpCat.{0}
    (wielandLevelZeroIsTerminal p)).homAddEquiv _ F).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

/-- Evaluation at the original constant integral generator is natural. -/
theorem wielandOrdinaryEvaluation_natural {F G : Sheaf (wielandTopology p) AddCommGrpCat.{0}}
    (f : wielandOrdinaryCoefficient p ⟶ F) (g : F ⟶ G) :
    wielandOrdinaryEvaluation G (f ≫ g) =
      (wielandAbelianGlobalSections p).map g (wielandOrdinaryEvaluation F f) := by
  change ((constantSheafAdj (wielandTopology p) AddCommGrpCat.{0}
    (wielandLevelZeroIsTerminal p)).homEquiv _ G (f ≫ g)) (⟨1⟩ : ULift.{0} ℤ) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

/-- The native Hom-from-constant-coefficient functor is represented by global
sections, with its original evaluation map. -/
def wielandOrdinaryEvaluationIso (p : ℕ) [Fact p.Prime] :
    preadditiveCoyoneda.obj (op (wielandOrdinaryCoefficient p)) ≅
      wielandAbelianGlobalSections p :=
  NatIso.ofComponents (fun F => (wielandOrdinaryEvaluation F).toAddCommGrpIso) fun g => by
    ext f
    exact wielandOrdinaryEvaluation_natural f g

/-- The original Hom-from-integers complex is represented by stalk invariants. -/
def wielandOrdinaryStalkInvariantsIso (p : ℕ) [Fact p.Prime] :
    preadditiveCoyoneda.obj (op (wielandOrdinaryCoefficient p)) ≅ abelianStalkInvariants p :=
  wielandOrdinaryEvaluationIso p ≪≫ globalSectionsAbelianStalkInvariantsIso p

/-- The actual ordinary sheaf cohomology in each nonnegative degree is the
homology of the invariant groups of the explicit stalks of the terms in any
chosen original sheaf injective resolution. -/
def wielandSheafCohomologyInvariantResolutionEquiv
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) (I : InjectiveResolution F) (d : ℕ) :
    Sheaf.H F d ≃+
      (((abelianStalkInvariants p).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology d :=
  resolutionHomologyEquiv (wielandOrdinaryStalkInvariantsIso p) I d

/-- The comparison commutes with maps of the original injective resolutions. -/
theorem wielandSheafCohomologyInvariantResolutionEquiv_natural
    {F G : Sheaf (wielandTopology p) AddCommGrpCat.{0}}
    {I : InjectiveResolution F} {J : InjectiveResolution G} {g : F ⟶ G}
    (φ : InjectiveResolution.Hom I J g) (d : ℕ) (x : Sheaf.H F d) :
    HomologicalComplex.homologyMap
      (((abelianStalkInvariants p).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) d
      (wielandSheafCohomologyInvariantResolutionEquiv F I d x) =
    wielandSheafCohomologyInvariantResolutionEquiv G J d (x.comp (Ext.mk₀ g) (add_zero d)) :=
  resolutionHomologyEquiv_natural (wielandOrdinaryStalkInvariantsIso p) φ d x

/-- In degree zero the actual sheaf cohomology is the native continuous
cohomology of its explicit stalk coefficient, with the underlying additive
group retained. -/
def wielandSheafH0ContinuousEquiv (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    Sheaf.H F 0 ≃+ continuousCohomology 0 (abelianStalkTopRep F) :=
  (Sheaf.H.equiv₀ F (wielandLevelZeroIsTerminal p)).trans
    (((globalSectionsAbelianStalkInvariantsIso p).app F).addCommGroupIsoToAddEquiv.trans
      ((underlyingIntegralAbelian.mapIso (ContinuousCohomology.zeroIso (abelianStalkTopRep F))).symm.addCommGroupIsoToAddEquiv))

end HigherToposTheory.WielandProfiniteSite

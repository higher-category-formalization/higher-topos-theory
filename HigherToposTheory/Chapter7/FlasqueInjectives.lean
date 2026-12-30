module

public import HigherToposTheory.Chapter7.OpenExtensionByZeroUniversal
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Injective sheaves are flasque

The rank-one sheaf supported on an open represents the actual sections of
any sheaf of modules on that open. Inclusion of support induces a monic
morphism of these representers. Consequently the extension property of
an injective sheaf gives surjectivity of every restriction map.
This applies the original coefficient of Hub #3832 to the
[released flasqueness handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3838#issuecomment-7981418077).
-/

public section

open CategoryTheory Opposite TopologicalSpace TopCat
open HigherToposTheory.OpenExtensionByZero

namespace HigherToposTheory.FlasqueCohomology

universe u

/-- An injective sheaf of modules is flasque on the original open-cover site. -/
theorem moduleInjective_isFlasque {X : TopCat.{u}} {R : Type u} [CommRing R]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) [Injective F] : TopCat.Sheaf.IsFlasque F := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  intro s
  let h : V.unop ≤ U.unop := leOfHom i.unop
  let η := (openFreeEquiv F V.unop).symm s
  obtain ⟨ψ, hψ⟩ := Injective.factors η (supportInclusion R h)
  refine ⟨openFreeEquiv F U.unop ψ, ?_⟩
  have e := openFreeEquiv_natural_open F V.unop h ψ
  rw [hψ, Equiv.apply_symm_apply] at e
  exact e.symm

noncomputable section

/-- Integer module structures on abelian groups, with the ring lifted to the
universe of the space. -/
def liftedIntegerModuleEquivalence : AddCommGrpCat.{u} ≌ ModuleCat.{u} (ULift.{u} ℤ) :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.symm.trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv)

/-- Postcompose ordinary abelian sheaves with the equivalence of coefficient
categories: equivalences preserve and reflect the sheaf condition. -/
def liftedIntegerSheafEquivalence (X : TopCat.{u}) :
    TopCat.Sheaf AddCommGrpCat.{u} X ≌ TopCat.Sheaf (ModuleCat.{u} (ULift.{u} ℤ)) X := by
  let e := liftedIntegerModuleEquivalence.{u}
  let ep := e.congrRight (E := (Opens X)ᵒᵖ)
  let : ObjectProperty.IsClosedUnderIsomorphisms
      (CategoryTheory.Presheaf.IsSheaf (A := ModuleCat.{u} (ULift.{u} ℤ))
        (Opens.grothendieckTopology X)) :=
    ⟨fun e h ↦ (CategoryTheory.Presheaf.isSheaf_of_iso_iff e).1 h⟩
  apply ep.congrFullSubcategory
  ext P
  exact (Presheaf.isSheaf_iff_isSheaf_comp (Opens.grothendieckTopology X) P e.functor).symm

/-- For ordinary abelian sheaves the same representer argument applies via
transport to the stock category of integer module sheaves. -/
theorem abelianInjective_isFlasque {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    [Injective F] : TopCat.Sheaf.IsFlasque F := by
  let e := liftedIntegerSheafEquivalence X
  let F' := e.functor.obj F
  let : Injective F' := (e.map_injective_iff F).2 inferInstance
  let : TopCat.Sheaf.IsFlasque F' := moduleInjective_isFlasque F'
  constructor
  intro U V i
  apply (liftedIntegerModuleEquivalence.{u}).functor.epi_of_epi_map
  change Epi (F'.obj.map i)
  infer_instance

end
end HigherToposTheory.FlasqueCohomology

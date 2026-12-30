module

public import HigherToposTheory.Chapter7.PadicAbelianStalk
public import HigherToposTheory.Chapter7.PadicOrdinaryFiniteCohomology
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Inflated finite representations and kernel-fixed injective coefficients

The native finite cyclic quotient inflation and the native kernel-fixed
coefficient functors are adjoint. Inflation into the actual abelian sheaf
category preserves monomorphisms. This implies that every finite
kernel-fixed ordinary representation of an injective abelian sheaf's stalk
is injective, a prerequisite for the cohomology comparison in HTT Warning
7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Rep TopRep ContRepresentation

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
local notation "QG" "[" p "," k "]" => Multiplicative (ZMod (p ^ k))

/-- The native topological representation obtained by giving a finite cyclic
representation the discrete topology and inflating along the original reduction. -/
def inflateFiniteTopRep (m : ℕ) (V : Rep.{0} ℤ QG[p,m]) : TopRep.{0} ℤ (PG p) := by
  let : Module ℤ V := V.hV2
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let : IsTopologicalAddGroup V := inferInstance
  let hsmul := @ContinuousSMul.mk ℤ V
    (@Module.toDistribMulAction ℤ V _ _ V.hV2).toDistribSMul.toSMul _ _
      (continuous_of_discreteTopology (f := fun x : ℤ × V => V.hV2.smul x.1 x.2))
  refine @TopRep.of ℤ (PG p) V _ _ _ V.hV1 V.hV2 _ _ hsmul
    (@ContRepresentation.ofMonoidHom ℤ (PG p) V _ _ V.hV1 _ _ V.hV2 {
    toFun g := ⟨V.ρ (padicReductionHom p m g), continuous_of_discreteTopology⟩
    map_one' := by
      ext x
      simp
    map_mul' g h := by
      ext x
      change V.ρ (padicReductionHom p m (g * h)) x =
        V.ρ (padicReductionHom p m g) (V.ρ (padicReductionHom p m h) x)
      rw [map_mul, map_mul]
      rfl })

/-- The inflated action is the original finite action composed with reduction. -/
@[simp]
theorem inflateFiniteTopRep_apply (m : ℕ) (V : Rep.{0} ℤ QG[p,m]) (g : PG p) (x : V) :
    (inflateFiniteTopRep m V).ρ g x = V.ρ (padicReductionHom p m g) x := rfl

/-- The inflated representation is a discrete integral coefficient object.
Its orbit maps factor through the actual continuous finite reduction. -/
def inflateFiniteDiscreteRep (m : ℕ) (V : Rep.{0} ℤ QG[p,m]) : DiscreteIntegralRep p := by
  refine ⟨inflateFiniteTopRep m V, ⟨rfl⟩, ?_⟩
  intro x
  let : TopologicalSpace V := (inflateFiniteTopRep m V).hV3
  let : TopologicalSpace (ZMod (p ^ m)) := ⊥
  let : DiscreteTopology (ZMod (p ^ m)) := ⟨rfl⟩
  have hc := (continuous_of_discreteTopology (f := fun a : ZMod (p ^ m) =>
    V.ρ (Multiplicative.ofAdd a) x)).comp (continuous_padicReduction (p := p) m)
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- The actual inflated coefficient morphism, retaining its original linear map. -/
def inflateFiniteDiscreteRepMap (m : ℕ) {V W : Rep.{0} ℤ QG[p,m]} (f : V ⟶ W) :
    inflateFiniteDiscreteRep m V ⟶ inflateFiniteDiscreteRep m W := by
  let : Module ℤ V := V.hV2
  let : Module ℤ W := W.hV2
  let : TopologicalSpace V := (inflateFiniteTopRep m V).hV3
  let : TopologicalSpace W := (inflateFiniteTopRep m W).hV3
  let : IsTopologicalAddGroup V := (inflateFiniteTopRep m V).hV4
  let : IsTopologicalAddGroup W := (inflateFiniteTopRep m W).hV4
  let : DiscreteTopology V := ⟨rfl⟩
  let L : V →L[ℤ] W := ⟨f.hom.toLinearMap, continuous_of_discreteTopology⟩
  refine ObjectProperty.homMk
    (@TopRep.ofHom ℤ (PG p) V W _ _ _ V.hV1 V.hV2 _ _
      (inflateFiniteTopRep m V).hV5 W.hV1 W.hV2 _ _ (inflateFiniteTopRep m W).hV5
      (inflateFiniteTopRep m V).ρ (inflateFiniteTopRep m W).ρ {
        toContinuousLinearMap := L
        isIntertwining' g := by
          ext x
          exact Rep.hom_comm_apply f (padicReductionHom p m g) x })

@[simp]
theorem inflateFiniteDiscreteRepMap_apply (m : ℕ) {V W : Rep.{0} ℤ QG[p,m]}
    (f : V ⟶ W) (x : V) : (inflateFiniteDiscreteRepMap m f).hom.hom x = f.hom x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite-quotient inflation into the discrete integral coefficient category. -/
def finiteIntegralInflation (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Rep.{0} ℤ QG[p,m] ⥤ DiscreteIntegralRep p where
  obj := inflateFiniteDiscreteRep m
  map := inflateFiniteDiscreteRepMap m
  map_id V := by
    apply ObjectProperty.hom_ext
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro x
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro x
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a coefficient morphism to the actual finite kernel-fixed
ordinary representations. -/
def finiteFixedIntegralRepMap (m : ℕ) {A B : DiscreteIntegralRep p} (f : A ⟶ B) :
    ordinaryFiniteRep A.obj m ⟶ ordinaryFiniteRep B.obj m := by
  let : Module ℤ A.obj := A.obj.hV2
  let : Module ℤ B.obj := B.obj.hV2
  let : Module ℤ (kernelFixedSubmodule A.obj m) := (kernelFixedSubmodule A.obj m).module
  let : Module ℤ (kernelFixedSubmodule B.obj m) := (kernelFixedSubmodule B.obj m).module
  refine Rep.ofHom {
    toLinearMap := (f.hom.hom.restrict (padicReductionHom p m).ker.subtype).mapInvariants.toLinearMap
    isIntertwining' q := by
      ext x
      obtain ⟨g, rfl⟩ := padicReductionHom_surjective m q
      change f.hom.hom ((finiteQuotientRepresentation A.obj m (padicReductionHom p m g)) x).val =
        ((finiteQuotientRepresentation B.obj m (padicReductionHom p m g))
          ((f.hom.hom.restrict (padicReductionHom p m).ker.subtype).mapInvariants x)).val
      rw [finiteQuotientRepresentation_apply, finiteQuotientRepresentation_apply]
      exact TopRep.hom_comm_apply f.hom g x.val }

@[simp]
theorem finiteFixedIntegralRepMap_val (m : ℕ) {A B : DiscreteIntegralRep p}
    (f : A ⟶ B) (x : kernelFixedSubmodule A.obj m) :
    ((finiteFixedIntegralRepMap m f).hom x).val = f.hom.hom x.val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The existing finite ordinary kernel-fixed representation functor. -/
def finiteFixedIntegralRep (p : ℕ) [Fact p.Prime] (m : ℕ) :
    DiscreteIntegralRep p ⥤ Rep.{0} ℤ QG[p,m] where
  obj A := ordinaryFiniteRep A.obj m
  map := finiteFixedIntegralRepMap m
  map_id A := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- An equivariant map out of an inflated finite representation has image in
the native kernel-fixed submodule, hence gives a finite quotient morphism. -/
def inflatedHomToFixed (m : ℕ) {V : Rep.{0} ℤ QG[p,m]} {A : DiscreteIntegralRep p}
    (f : inflateFiniteDiscreteRep m V ⟶ A) : V ⟶ ordinaryFiniteRep A.obj m := by
  let : Module ℤ V := V.hV2
  let : Module ℤ A.obj := A.obj.hV2
  let : Module ℤ (kernelFixedSubmodule A.obj m) := (kernelFixedSubmodule A.obj m).module
  let : TopologicalSpace V := (inflateFiniteTopRep m V).hV3
  let : IsTopologicalAddGroup V := (inflateFiniteTopRep m V).hV4
  let L : V →ₗ[ℤ] A.obj :=
    (@ContIntertwiningMap.toContinuousLinearMap ℤ (PG p) V A.obj _ _
      V.hV1 (inflateFiniteTopRep m V).hV3 (inflateFiniteTopRep m V).hV4 V.hV2
      A.obj.hV1 A.obj.hV3 A.obj.hV4 A.obj.hV2 (inflateFiniteTopRep m V).ρ A.obj.ρ
      f.hom.hom).toLinearMap
  have hker (x : V) : L x ∈ kernelFixedSubmodule A.obj m := by
    apply (mem_kernelFixedSubmodule_iff A.obj m _).2
    intro g hg
    have he := TopRep.hom_comm_apply f.hom (Multiplicative.ofAdd g) x
    change L (V.ρ (padicReductionHom p m (Multiplicative.ofAdd g)) x) =
      A.obj.ρ (Multiplicative.ofAdd g) (L x) at he
    have hq : padicReductionHom p m (Multiplicative.ofAdd g) = 1 := hg
    rw [hq, map_one, one_apply_eq_self] at he
    exact he.symm
  refine Rep.ofHom {
    toLinearMap := L.codRestrict _ hker
    isIntertwining' q := by
      ext x
      obtain ⟨g, rfl⟩ := padicReductionHom_surjective m q
      change L (V.ρ (padicReductionHom p m g) x) =
        ((finiteQuotientRepresentation A.obj m (padicReductionHom p m g)) ⟨L x, hker x⟩).val
      rw [finiteQuotientRepresentation_apply]
      exact TopRep.hom_comm_apply f.hom g x }

@[simp]
theorem inflatedHomToFixed_val (m : ℕ) {V : Rep.{0} ℤ QG[p,m]} {A : DiscreteIntegralRep p}
    (f : inflateFiniteDiscreteRep m V ⟶ A) (x : V) :
    ((inflatedHomToFixed m f).hom x).val = f.hom.hom x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compose a finite quotient morphism into the invariant coefficients with the
native inclusion to get the corresponding inflated coefficient morphism. -/
def fixedHomToInflated (m : ℕ) {V : Rep.{0} ℤ QG[p,m]} {A : DiscreteIntegralRep p}
    (f : V ⟶ ordinaryFiniteRep A.obj m) : inflateFiniteDiscreteRep m V ⟶ A := by
  let : Module ℤ V := V.hV2
  let : Module ℤ A.obj := A.obj.hV2
  let : Module ℤ (kernelFixedSubmodule A.obj m) := (kernelFixedSubmodule A.obj m).module
  let : TopologicalSpace V := (inflateFiniteTopRep m V).hV3
  let : IsTopologicalAddGroup V := (inflateFiniteTopRep m V).hV4
  let : DiscreteTopology V := ⟨rfl⟩
  let L : V →L[ℤ] A.obj := ⟨(kernelFixedSubmodule A.obj m).subtype.comp f.hom.toLinearMap,
    continuous_of_discreteTopology⟩
  refine ObjectProperty.homMk
    (@TopRep.ofHom ℤ (PG p) V A.obj _ _ _ V.hV1 V.hV2 _ _
      (inflateFiniteTopRep m V).hV5 A.obj.hV1 A.obj.hV2 _ _ A.obj.hV5
      (inflateFiniteTopRep m V).ρ A.obj.ρ {
        toContinuousLinearMap := L
        isIntertwining' g := by
          ext x
          change (f.hom (V.ρ (padicReductionHom p m g) x)).val =
            A.obj.ρ g (f.hom x).val
          have he := congrArg Subtype.val (Rep.hom_comm_apply f (padicReductionHom p m g) x)
          exact he.trans (finiteQuotientRepresentation_apply A.obj m g (f.hom x)) })

@[simp]
theorem fixedHomToInflated_apply (m : ℕ) {V : Rep.{0} ℤ QG[p,m]} {A : DiscreteIntegralRep p}
    (f : V ⟶ ordinaryFiniteRep A.obj m) (x : V) :
    (fixedHomToInflated m f).hom.hom x = (f.hom x).val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual additive Hom equivalence for finite quotient inflation and native
kernel-fixed ordinary coefficients. -/
def finiteIntegralInflationHomEquiv (m : ℕ) (V : Rep.{0} ℤ QG[p,m]) (A : DiscreteIntegralRep p) :
    ((finiteIntegralInflation p m).obj V ⟶ A) ≃+ (V ⟶ (finiteFixedIntegralRep p m).obj A) where
  toFun := inflatedHomToFixed m
  invFun := fixedHomToInflated m
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro x
    rfl
  right_inv f := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    rfl
  map_add' f g := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite quotient inflation is left adjoint to taking the native
finite kernel-fixed ordinary representation. -/
def finiteIntegralInflationAdjunction (p : ℕ) [Fact p.Prime] (m : ℕ) :
    finiteIntegralInflation p m ⊣ finiteFixedIntegralRep p m :=
  Adjunction.mkOfHomEquiv {
    homEquiv V A := (finiteIntegralInflationHomEquiv m V A).toEquiv
    homEquiv_naturality_left_symm := by
      intro X Y A f g
      apply ObjectProperty.hom_ext
      apply TopRep.hom_ext
      let : Module ℤ ((finiteIntegralInflation p m).obj X).obj :=
        ((finiteIntegralInflation p m).obj X).obj.hV2
      let : Module ℤ A.obj := A.obj.hV2
      apply DFunLike.ext
      intro x
      rfl
    homEquiv_naturality_right := by
      intro V A B f g
      apply Rep.hom_ext
      apply DFunLike.ext
      intro x
      apply Subtype.ext
      rfl }

set_option backward.isDefEq.respectTransparency false in
/-- A native finite representation monomorphism remains a monomorphism after
inflation to its actual invariant-submodule abelian sheaf. Each component
is a restriction of the original injective coefficient homomorphism. -/
instance finiteIntegralInflationSheaf_preservesMonomorphisms (p : ℕ) [Fact p.Prime]
    (m : ℕ) : (finiteIntegralInflation p m ⋙ discreteIntegralToAbelianSheaf p).PreservesMonomorphisms where
  preserves {V W} f := by
    intro
    apply (sheafToPresheaf (wielandTopology p) AddCommGrpCat.{0}).mono_of_mono_map
    let : ∀ n : (WielandObj p)ᵒᵖ, Mono
        (((sheafToPresheaf (wielandTopology p) AddCommGrpCat.{0}).map
          ((finiteIntegralInflation p m ⋙ discreteIntegralToAbelianSheaf p).map f)).app n) := by
      intro n
      change Mono (((discreteIntegralToAbelianSheaf p).map ((finiteIntegralInflation p m).map f)).hom.app n)
      apply (AddCommGrpCat.mono_iff_injective _).2
      intro x y hxy
      apply Subtype.ext
      apply (Rep.mono_iff_injective f).1 inferInstance
      exact congrArg Subtype.val hxy
    exact NatTrans.mono_of_mono_app _

/-- The composed inflation into actual abelian sheaves is left adjoint to
taking the native finite ordinary fixed representation of the abelian stalk. -/
def finiteIntegralSheafAdjunction (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (finiteIntegralInflation p m ⋙ discreteIntegralToAbelianSheaf p) ⊣
      (abelianSheafToDiscreteIntegralRep p ⋙ finiteFixedIntegralRep p m) :=
  (finiteIntegralInflationAdjunction p m).comp (discreteIntegralRepEquivAbelianSheaf p).toAdjunction

/-- The finite ordinary kernel-fixed representation of the actual abelian stalk
of an injective abelian sheaf is injective, by the actual adjunction and
preservation of monomorphisms. -/
theorem injective_ordinaryFiniteRep_abelianStalk
    (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) [Injective F] (m : ℕ) :
    Injective (ordinaryFiniteRep (abelianStalkTopRep F) m) :=
  (finiteIntegralSheafAdjunction p m).map_injective F inferInstance

end HigherToposTheory.WielandProfiniteSite

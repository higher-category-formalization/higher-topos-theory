module

public import HigherToposTheory.Chapter7.OpenExtensionByZero
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The extension-by-zero boundary sequence

For an open subset `W` of `X`, restriction of locally constant functions to
the closed complement gives a sheaf morphism. Its kernel consists of the
functions supported in `W`. The map is locally surjective on the original
opens, hence epic, even though its map on global sections need not be
surjective. These are the actual maps in a short exact sequence of sheaves of
modules on the open-cover site.

Adapted from the verified implementation handoffs for Hub #3832
([kernel and local surjectivity](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3832#issuecomment-7981028511),
[cokernel](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3832#issuecomment-7981079343)).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set

namespace HigherToposTheory.OpenExtensionByZero

universe u
noncomputable section

variable {X : TopCat.{u}} (R : Type u) [CommRing R]

/-- The closed complement, with its actual subspace topology. -/
abbrev boundarySpace (W : Opens X) : TopCat.{u} := TopCat.of ((W : Set X)ᶜ : Set X)

/-- The inclusion of the closed complement. -/
def boundaryInclusion (W : Opens X) : boundarySpace W ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The relative open in the closed complement. -/
abbrev boundaryOpen (W U : Opens X) : Opens (boundarySpace W) :=
  (Opens.map (boundaryInclusion W)).obj U

/-- The direct image of the locally constant coefficient sheaf on the closed complement. -/
def boundarySheaf (W : Opens X) : TopCat.Sheaf (ModuleCat.{u} R) X :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (boundaryInclusion W)).obj
    (sheaf R (⊤ : Opens (boundarySpace W)))

/-- Inclusion of supported functions into all locally constant functions. -/
abbrev includeSupportLinear (W U : Opens X) : supported R W U →ₗ[R] supported R ⊤ U :=
  supportInclusionLinear R (le_top : W ≤ ⊤) U

/-- The inclusion on the actual sheaves. -/
abbrev includeSupport (W : Opens X) : sheaf R W ⟶ sheaf R ⊤ :=
  supportInclusion R (le_top : W ≤ ⊤)

/-- Restriction of locally constant functions to the relative open of the complement. -/
def boundaryRestrictLinear (W U : Opens X) :
    supported R ⊤ U →ₗ[R] supported R ⊤ (boundaryOpen W U) where
  toFun s := ⟨fun y ↦ s.val ⟨y.val.val, y.property⟩, by
    refine ⟨fun y ↦ ?_, fun _ h ↦ (h trivial).elim⟩
    obtain ⟨O, hO, hy, he⟩ := s.property.1 ⟨y.val.val, y.property⟩
    exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hy,
      fun z hz ↦ he ⟨z.val.val, z.property⟩ hz⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The literal restriction morphism into the direct image of the boundary coefficient. -/
def boundaryRestriction (W : Opens X) : sheaf R ⊤ ⟶ boundarySheaf R W :=
  ObjectProperty.homMk {
    app U := ModuleCat.ofHom (boundaryRestrictLinear R W U.unop)
    naturality _ _ _ := by ext s; rfl }

/-- A constant function, as a section on any open. -/
def constantSection (U : Opens X) (r : R) : supported R ⊤ U :=
  ⟨fun _ ↦ r, ⟨fun _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ ↦ rfl⟩,
    fun _ h ↦ (h trivial).elim⟩⟩

theorem boundaryRestrictLinear_include (W U : Opens X) (s : supported R W U) :
    boundaryRestrictLinear R W U (includeSupportLinear R W U s) = 0 := by
  apply Subtype.ext
  funext y
  exact s.property.2 ⟨y.val.val, y.property⟩ y.val.property

theorem boundaryRestrictLinear_eq_zero_iff (W U : Opens X) (s : supported R ⊤ U) :
    boundaryRestrictLinear R W U s = 0 ↔ ∀ x : U, (x : X) ∉ W → s.val x = 0 := by
  constructor
  · intro e x hx
    exact congrArg (fun t : supported R ⊤ (boundaryOpen W U) ↦
      t.val ⟨⟨x.val, hx⟩, x.property⟩) e
  · intro h
    apply Subtype.ext
    funext y
    exact h ⟨y.val.val, y.property⟩ y.val.property

/-- The sequence is exact at the middle term on every open. -/
theorem exact_on_opens (W U : Opens X) :
    (includeSupportLinear R W U).range = (boundaryRestrictLinear R W U).ker := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact boundaryRestrictLinear_include R W U x
  · intro h
    exact ⟨⟨s.val, s.property.1, (boundaryRestrictLinear_eq_zero_iff R W U s).mp h⟩, rfl⟩

/-- Every section on the relative open in the complement lifts locally in the
ambient space. Outside the support open, take a genuine locally constant
relative neighborhood and a constant lift on a corresponding ambient open. -/
theorem boundaryRestrictLinear_local_lift (W U : Opens X)
    (s : supported R ⊤ (boundaryOpen W U)) (x : U) :
    ∃ (V : Opens X) (h : V ≤ U), (x : X) ∈ V ∧
      ∃ t : supported R ⊤ V,
        boundaryRestrictLinear R W V t =
          restrict R ⊤ (show boundaryOpen W V ≤ boundaryOpen W U from fun _ hy ↦ h hy) s := by
  by_cases hx : (x : X) ∈ W
  · refine ⟨U ⊓ W, inf_le_left, ⟨x.property, hx⟩, 0, ?_⟩
    apply Subtype.ext
    funext y
    exact (y.val.property y.property.2).elim
  · let y : boundaryOpen W U := ⟨⟨x.val, hx⟩, x.property⟩
    obtain ⟨T, hT, hyT, he⟩ := s.property.1 y
    obtain ⟨O, hO, eq⟩ := isOpen_induced_iff.mp hT
    let V : Opens X := ⟨(U : Set X) ∩ O, U.isOpen.inter hO⟩
    have hm : x.val ∈ O := show y.val ∈ Subtype.val ⁻¹' O from eq.symm ▸ hyT
    refine ⟨V, inter_subset_left, ⟨x.property, hm⟩, constantSection R V (s.val y), ?_⟩
    apply Subtype.ext
    funext z
    exact (he ⟨z.val, z.property.1⟩
      (show z.val ∈ T from eq ▸ (show z.val ∈ Subtype.val ⁻¹' O from z.property.2))).symm

/-- The boundary restriction is locally surjective on the stock open-cover site. -/
theorem boundaryRestriction_locallySurjective (W : Opens X) :
    TopCat.Presheaf.IsLocallySurjective (boundaryRestriction R W).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hx
  obtain ⟨V, h, hxV, t, e⟩ := boundaryRestrictLinear_local_lift R W U s ⟨x, hx⟩
  exact ⟨V, h, ⟨t, e⟩, hxV⟩

/-- The literal boundary restriction is an epimorphism of sheaves. -/
instance boundaryRestriction_epi (W : Opens X) : Epi (boundaryRestriction R W) :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp (boundaryRestriction_locallySurjective R W)

theorem includeSupportLinear_injective (W U : Opens X) :
    Function.Injective (includeSupportLinear R W U) :=
  supportInclusionLinear_injective R (le_top : W ≤ ⊤) U

/-- Sheaf morphisms of modules agree if they agree on every actual section. -/
theorem moduleSheaf_hom_ext {F G : X.Sheaf (ModuleCat.{u} R)} {f g : F ⟶ G}
    (h : ∀ U : Opens X, ∀ s : F.presheaf.obj (op U),
      f.hom.app (op U) s = g.hom.app (op U) s) : f = g := by
  apply ObjectProperty.hom_ext
  apply TopCat.Presheaf.ext
  intro U
  apply ModuleCat.hom_ext
  ext s
  exact h U s

theorem includeSupport_mono (W : Opens X) : Mono (includeSupport R W) := inferInstance

theorem includeSupport_comp_boundaryRestriction (W : Opens X) :
    includeSupport R W ≫ boundaryRestriction R W = 0 := by
  apply moduleSheaf_hom_ext R
  intro U s
  exact boundaryRestrictLinear_include R W U s

/-- A map whose restrictions to the complement vanish factors through supported functions. -/
def liftToSupport {W U : Opens X} {M : Type u} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] supported R ⊤ U)
    (h : ∀ z, boundaryRestrictLinear R W U (f z) = 0) :
    M →ₗ[R] supported R W U where
  toFun z := ⟨(f z).val, (f z).property.1, (boundaryRestrictLinear_eq_zero_iff R W U (f z)).mp (h z)⟩
  map_add' x y := includeSupportLinear_injective R W U (f.map_add x y)
  map_smul' r x := includeSupportLinear_injective R W U (f.map_smul r x)

/-- Factor a sheaf morphism annihilated by boundary restriction through the supported coefficient. -/
def intoKernel (W : Opens X) {T : X.Sheaf (ModuleCat.{u} R)} (f : T ⟶ sheaf R ⊤)
    (e : f ≫ boundaryRestriction R W = 0) : T ⟶ sheaf R W := by
  let q (U : Opens X) : T.presheaf.obj (op U) →ₗ[R] supported R W U :=
    liftToSupport R (f.hom.app (op U)).hom
      (fun z ↦ congrArg (fun l ↦ l.hom.app (op U) z) e)
  exact ObjectProperty.homMk {
    app U := ModuleCat.ofHom (q U.unop)
    naturality U V g := by
      apply ModuleCat.hom_ext
      ext z
      exact includeSupportLinear_injective R W V.unop
        (ConcreteCategory.congr_hom (f.hom.naturality g) z) }

/-- The supported coefficient is the categorical kernel of the boundary restriction. -/
def kernelOfBoundaryRestriction (W : Opens X) :
    IsLimit (KernelFork.ofι (includeSupport R W) (includeSupport_comp_boundaryRestriction R W)) :=
  KernelFork.IsLimit.ofι' _ _ fun f e ↦
    ⟨intoKernel R W f e, moduleSheaf_hom_ext R (fun _ _ ↦ rfl)⟩

/-- The boundary restriction is the categorical cokernel of the support inclusion. -/
def cokernelOfIncludeSupport (W : Opens X) :
    IsColimit (CokernelCofork.ofπ (boundaryRestriction R W)
      (includeSupport_comp_boundaryRestriction R W)) :=
  Abelian.epiIsCokernelOfKernel _ (kernelOfBoundaryRestriction R W)

/-- The genuine ordinary short complex on the closed complement. -/
def boundaryShortComplex (W : Opens X) :
    ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  ShortComplex.mk (includeSupport R W) (boundaryRestriction R W)
    (includeSupport_comp_boundaryRestriction R W)

/-- The actual extension-by-zero coefficient, constant coefficient and
closed pushforward form a short exact sequence of sheaves of modules. -/
theorem boundaryShortComplex_shortExact (W : Opens X) :
    (boundaryShortComplex R W).ShortExact :=
  ShortComplex.ShortExact.mk' ((boundaryShortComplex R W).exact_of_f_is_kernel
    (kernelOfBoundaryRestriction R W)) (show Mono (includeSupport R W) from inferInstance)
    (show Epi (boundaryRestriction R W) from inferInstance)

/-- On a preconnected space every global section of the locally constant
coefficient takes the same value at every pair of points. -/
theorem globalSection_constant [PreconnectedSpace X] (s : supported R ⊤ (⊤ : Opens X))
    (p q : X) : s.val ⟨p, trivial⟩ = s.val ⟨q, trivial⟩ := by
  let f : X → R := fun x ↦ s.val ⟨x, trivial⟩
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨O, hO, hx, he⟩ := s.property.1 ⟨x, trivial⟩
    exact ⟨O, hO, hx, fun y hy ↦ he ⟨y, trivial⟩ hy⟩
  exact hf.apply_eq_of_preconnectedSpace p q

/-- The open obtained by removing two points of a T1 space. -/
def puncturedOpen [T1Space X] (p q : X) : Opens X :=
  ⟨({p, q} : Set X)ᶜ, (Set.Finite.insert p (Set.finite_singleton q)).isClosed.isOpen_compl⟩

/-- On the two-point closed complement, the function assigning 0 to the
first point and 1 to the second is a locally constant section. -/
def boundarySeparatingSection [T1Space X] (p q : X) (hpq : p ≠ q) :
    supported R ⊤ (boundaryOpen (puncturedOpen p q) ⊤) := by
  classical
  let A := boundarySpace (puncturedOpen p q)
  let B := boundaryOpen (puncturedOpen p q) ⊤
  let f (z : B) : R := if z.val.val = q then 1 else 0
  have side (z : B) : z.val.val = p ∨ z.val.val = q := by
    simpa [A, boundarySpace, puncturedOpen] using z.val.property
  refine ⟨f, ⟨fun x ↦ ?_, fun _ hn ↦ (hn trivial).elim⟩⟩
  rcases side x with hx | hx
  · let O : Set A := Subtype.val ⁻¹' ({q} : Set X)ᶜ
    refine ⟨O, isOpen_compl_singleton.preimage continuous_subtype_val, ?_, ?_⟩
    · change x.val.val ≠ q
      exact fun e ↦ hpq (hx.symm.trans e)
    · intro y hy
      have hq : y.val.val ≠ q := hy
      simp [f, hx, hpq, hq]
  · let O : Set A := Subtype.val ⁻¹' ({p} : Set X)ᶜ
    refine ⟨O, isOpen_compl_singleton.preimage continuous_subtype_val, ?_, ?_⟩
    · change x.val.val ≠ p
      exact fun e ↦ hpq.symm (hx.symm.trans e)
    · intro y hy
      have hp : y.val.val ≠ p := hy
      simp [f, hx, (side y).resolve_left hp]

/-- Even though the boundary map is epic, a section on the complement of
two points in a preconnected T1 space need not extend globally. -/
theorem puncturedBoundary_not_surjective [T1Space X] [PreconnectedSpace X] [Nontrivial R]
    (p q : X) (hpq : p ≠ q) :
    ¬ Function.Surjective (boundaryRestrictLinear R (puncturedOpen p q) ⊤) := by
  classical
  rintro sur
  obtain ⟨s, e⟩ := sur (boundarySeparatingSection R p q hpq)
  have hp : p ∈ ((puncturedOpen p q : Opens X) : Set X)ᶜ := by simp [puncturedOpen]
  have hq : q ∈ ((puncturedOpen p q : Opens X) : Set X)ᶜ := by simp [puncturedOpen]
  have lp := congrArg (fun t : supported R ⊤ (boundaryOpen (puncturedOpen p q) ⊤) ↦
    t.val ⟨⟨p, hp⟩, trivial⟩) e
  have lq := congrArg (fun t : supported R ⊤ (boundaryOpen (puncturedOpen p q) ⊤) ↦
    t.val ⟨⟨q, hq⟩, trivial⟩) e
  change s.val ⟨p, trivial⟩ = (if p = q then 1 else 0) at lp
  change s.val ⟨q, trivial⟩ = (if q = q then 1 else 0) at lq
  simp [hpq] at lp
  simp at lq
  exact zero_ne_one (lp.symm.trans ((globalSection_constant R s p q).trans lq))

end

end HigherToposTheory.OpenExtensionByZero

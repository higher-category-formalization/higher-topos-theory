module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The coefficient supported on an open subset

For an open `W` in a space `X` and a commutative ring `R`, the extension-by-zero
coefficient has, on each open `U`, the module of locally constant functions on
`U` vanishing outside `W`. The restriction maps are the original function
restrictions. This module constructs the actual sheaf of `R`-modules on the
open-cover site. It is an ordinary sheaf-theoretic prerequisite to HTT
Counterexample 6.5.4.8, adapting the
[verified implementation handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3832#issuecomment-7980963219)
to the stock `TopCat.Sheaf` and `ModuleCat` API.
-/

@[expose] public section

open CategoryTheory Opposite Set TopologicalSpace

namespace HigherToposTheory.OpenExtensionByZero

universe u

variable {X : TopCat.{u}} (R : Type u)

/-- A function on an open subset is locally constant if every point has an
ambient open neighborhood on which its restriction to the given open is constant. -/
def locallyConstantOn {U : Opens X} (f : U → R) : Prop :=
  ∀ x : U, ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
    ∀ y : U, (y : X) ∈ O → f y = f x

/-- Ambient open-neighborhood local constancy agrees with the usual local constancy
on the open subspace. -/
theorem locallyConstantOn_iff {U : Opens X} (f : U → R) :
    locallyConstantOn R f ↔ IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  constructor
  · intro h x
    obtain ⟨O, hO, hx, he⟩ := h x
    exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hx, he⟩
  · intro h x
    obtain ⟨O, hO, hx, he⟩ := h x
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hO
    exact ⟨V, hV, hx, he⟩

variable [CommRing R]

/-- The submodule of locally constant functions on `U` that vanish off `W`. -/
def supported (W U : Opens X) : Submodule R (U → R) where
  carrier := {f | locallyConstantOn R f ∧ ∀ x : U, (x : X) ∉ W → f x = 0}
  zero_mem' := ⟨fun _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  add_mem' := fun {f g} hf hg ↦ by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨O, hO, hxO, hfo⟩ := hf.1 x
      obtain ⟨P, hP, hxP, hgp⟩ := hg.1 x
      exact ⟨O ∩ P, hO.inter hP, ⟨hxO, hxP⟩,
        fun y hy ↦ congrArg₂ (· + ·) (hfo y hy.1) (hgp y hy.2)⟩
    · change f x + g x = 0
      rw [hf.2 x hx, hg.2 x hx, add_zero]
  smul_mem' := fun r {f} hf ↦ by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨O, hO, hxO, hfo⟩ := hf.1 x
      exact ⟨O, hO, hxO, fun y hy ↦ congrArg (r • ·) (hfo y hy)⟩
    · change r • f x = 0
      rw [hf.2 x hx, smul_zero]

/-- A supported function is locally constant on its domain. -/
theorem supported_locallyConstant {W U : Opens X} (f : supported R W U) :
    locallyConstantOn R (f : U → R) := f.property.1

/-- A supported function vanishes on points outside the support open. -/
theorem supported_zero_off {W U : Opens X} (f : supported R W U) (x : U)
    (hx : (x : X) ∉ W) : f.val x = 0 := f.property.2 x hx

/-- The linear restriction map is restriction of the actual supported function. -/
def restrict (W : Opens X) {U V : Opens X} (h : V ≤ U) :
    supported R W U →ₗ[R] supported R W V where
  toFun f := ⟨fun x ↦ f.val ⟨x.val, h x.property⟩, by
    refine ⟨fun x ↦ ?_, fun x hx ↦ f.property.2 ⟨_, h x.property⟩ hx⟩
    obtain ⟨O, hO, hxO, he⟩ := f.property.1 ⟨x.val, h x.property⟩
    exact ⟨O, hO, hxO, fun y hy ↦ he ⟨y.val, h y.property⟩ hy⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrict_apply (W : Opens X) {U V : Opens X} (h : V ≤ U)
    (f : supported R W U) (x : V) :
    (restrict R W h f).val x = f.val ⟨x.val, h x.property⟩ := rfl

/-- A presheaf of actual modules with supported functions as its sections. -/
def presheaf (W : Opens X) : TopCat.Presheaf (ModuleCat.{u} R) X where
  obj U := ModuleCat.of R (supported R W U.unop)
  map f := ModuleCat.ofHom (restrict R W (leOfHom f.unop))
  map_id _ := by ext f x; rfl
  map_comp _ _ := by ext f x; rfl

@[simp] theorem presheaf_map_apply (W : Opens X) {U V : Opens X} (h : V ≤ U)
    (f : supported R W U) :
    (presheaf R W).map (homOfLE h).op f = restrict R W h f := rfl

/-- The supported functions satisfy the stock sheaf condition for the open-cover site. -/
theorem presheaf_isSheaf (W : Opens X) : (presheaf R W).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  classical
  intro I U sf hs
  choose index index_mem using fun x : (iSup U : Opens X) ↦ Opens.mem_iSup.mp x.property
  let f : ↥(iSup U) → R := fun x ↦ (sf (index x)).val ⟨x.val, index_mem x⟩
  have hf (i : I) (x : U i) : f ⟨x.val, (le_iSup U i) x.property⟩ = (sf i).val x := by
    let z : ↥(iSup U) := ⟨x.val, (le_iSup U i) x.property⟩
    have he := congrArg (fun t : supported R W (U (index z) ⊓ U i) ↦
      t.val ⟨x.val, ⟨index_mem z, x.property⟩⟩) (hs (index z) i)
    exact he
  have hfmem : f ∈ supported R W (iSup U) := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · let i := index x
      let z : U i := ⟨x.val, index_mem x⟩
      obtain ⟨O, hO, hxO, he⟩ := (sf i).property.1 z
      refine ⟨O ∩ (U i : Set X), hO.inter (U i).isOpen, ⟨hxO, index_mem x⟩, ?_⟩
      intro y hy
      have hy' : f y = (sf i).val ⟨y.val, hy.2⟩ := hf i ⟨y.val, hy.2⟩
      have hx' : f x = (sf i).val z := hf i z
      exact hy'.trans ((he ⟨y.val, hy.2⟩ hy.1).trans hx'.symm)
    · exact (sf (index x)).property.2 ⟨x.val, index_mem x⟩ hx
  refine ⟨⟨f, hfmem⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hf i x
  · intro t ht
    apply Subtype.ext
    funext x
    exact congrArg (fun s : supported R W (U (index x)) ↦
      s.val ⟨x.val, index_mem x⟩) (ht (index x))

/-- The genuine sheaf of modules of locally constant functions supported on `W`. -/
def sheaf (W : Opens X) : TopCat.Sheaf (ModuleCat.{u} R) X :=
  ⟨presheaf R W, presheaf_isSheaf R W⟩

/-- The constant unit section over the support open itself. -/
def unitSection (W : Opens X) : supported R W W :=
  ⟨fun _ ↦ 1, ⟨fun _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ ↦ rfl⟩,
    fun x hx ↦ (hx x.property).elim⟩⟩

/-- Enlarge the allowed support without changing the underlying functions. -/
def supportInclusionLinear {W V : Opens X} (h : W ≤ V) (U : Opens X) :
    supported R W U →ₗ[R] supported R V U where
  toFun f := ⟨f.val, f.property.1, fun x hx ↦ f.property.2 x (fun hxW ↦ hx (h hxW))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The literal inclusion of supported sheaves for an inclusion of support opens. -/
def supportInclusion {W V : Opens X} (h : W ≤ V) : sheaf R W ⟶ sheaf R V :=
  ObjectProperty.homMk {
    app U := ModuleCat.ofHom (supportInclusionLinear R h U.unop)
    naturality _ _ _ := by ext s; rfl }

theorem supportInclusionLinear_injective {W V : Opens X} (h : W ≤ V) (U : Opens X) :
    Function.Injective (supportInclusionLinear R h U) := by
  intro s t e
  exact Subtype.ext (congrArg (fun a : supported R V U ↦ a.val) e)

/-- The inclusion is monic in the actual sheaf category. -/
instance supportInclusion_mono {W V : Opens X} (h : W ≤ V) : Mono (supportInclusion R h) where
  right_cancellation f g e := by
    apply ObjectProperty.hom_ext
    apply TopCat.Presheaf.ext
    intro U
    apply ModuleCat.hom_ext
    ext s
    exact supportInclusionLinear_injective R h U
      (congrArg (fun l ↦ l.hom.app (op U) s) e)

/-- At the smaller open the inclusion sends its unit to the restriction of the larger unit. -/
@[simp] theorem supportInclusion_unit {W V : Opens X} (h : W ≤ V) :
    (supportInclusion R h).hom.app (op W) (unitSection R W) =
      restrict R V h (unitSection R V) := rfl

/-- The open fiber of the original function over the value `r`. -/
def fiberOpen (W U : Opens X) (f : supported R W U) (r : R) : Opens X where
  carrier := {x | ∃ hx : x ∈ U, f.val ⟨x, hx⟩ = r}
  is_open' := by
    apply isOpen_iff_forall_mem_open.2
    rintro x ⟨hx, hfx⟩
    obtain ⟨O, hO, hxO, he⟩ := f.property.1 ⟨x, hx⟩
    refine ⟨O ∩ (U : Set X), ?_, hO.inter U.isOpen, ⟨hxO, hx⟩⟩
    rintro y ⟨hyO, hyU⟩
    exact ⟨hyU, (he ⟨y, hyU⟩ hyO).trans hfx⟩

@[simp] theorem mem_fiberOpen (W U : Opens X) (f : supported R W U) (r : R) (x : X) :
    x ∈ fiberOpen R W U f r ↔ ∃ hx : x ∈ U, f.val ⟨x, hx⟩ = r := Iff.rfl

/-- Each fiber belongs to the original domain. -/
theorem fiberOpen_le (W U : Opens X) (f : supported R W U) (r : R) :
    fiberOpen R W U f r ≤ U := fun _ hx ↦ hx.choose

/-- A nonzero fiber belongs to the support open. -/
theorem fiberOpen_le_support_of_ne_zero (W U : Opens X) (f : supported R W U)
    {r : R} (hr : r ≠ 0) : fiberOpen R W U f r ≤ W := by
  rintro x ⟨hx, hfx⟩
  by_contra hn
  exact hr (hfx.symm.trans (f.property.2 ⟨x, hx⟩ hn))

/-- The actual fibers, including the zero fiber, cover the domain. -/
theorem iSup_fiberOpen (W U : Opens X) (f : supported R W U) :
    (⨆ r : R, fiberOpen R W U f r) = U := by
  apply le_antisymm (iSup_le fun r ↦ fiberOpen_le R W U f r)
  intro x hx
  exact Opens.mem_iSup.mpr ⟨f.val ⟨x, hx⟩, hx, rfl⟩

end HigherToposTheory.OpenExtensionByZero

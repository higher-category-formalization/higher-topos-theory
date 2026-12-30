module

public import HigherToposTheory.Chapter7.OpenExtensionByZero

/-!
# The universal property of the open extension-by-zero coefficient

A morphism from the sheaf of supported locally constant `R`-valued functions
is determined by the image of the constant unit section on its support open.
To construct the inverse, glue scalar multiples of this image on each
nonzero fiber of a supported function, and the zero section on its zero
fiber. All maps are in the stock category of module-valued sheaves.

The argument adapts [the released Hub #3832 handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3832#issuecomment-7980963219)
to Mathlib's actual open-cover gluing API. It is a prerequisite to HTT
Counterexample 6.5.4.8.
-/

public section

open CategoryTheory Opposite TopologicalSpace TopCat

namespace HigherToposTheory.OpenExtensionByZero

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- The actual module of sections of the target sheaf on an open. -/
abbrev Sections (F : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens X) : Type u :=
  F.1.obj (op U)

/-- The actual linear restriction map of the target sheaf. -/
abbrev sectionRestrict (F : TopCat.Sheaf (ModuleCat.{u} R) X) {U V : Opens X} (h : V ≤ U) :
    Sections F U →ₗ[R] Sections F V := (F.1.map (homOfLE h).op).hom

@[simp] theorem sectionRestrict_comp (F : TopCat.Sheaf (ModuleCat.{u} R) X) {U V T : Opens X}
    (h : V ≤ U) (v : T ≤ V) (x : Sections F U) :
    sectionRestrict F v (sectionRestrict F h x) = sectionRestrict F (v.trans h) x := by
  change F.1.map (homOfLE v).op (F.1.map (homOfLE h).op x) =
    F.1.map (homOfLE (v.trans h)).op x
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp] theorem sectionRestrict_refl (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (U : Opens X) (x : Sections F U) : sectionRestrict F (le_refl U) x = x := by
  change F.1.map (𝟙 (op U)) x = x
  simp

private theorem eq_on_empty (F : TopCat.Sheaf (ModuleCat.{u} R) X) {U : Opens X} (h : U = ⊥)
    (x y : Sections F U) : x = y := by
  subst U
  apply TopCat.Presheaf.IsSheaf.section_ext (F := F.1) F.property
  intro x hx
  simp at hx

private theorem eq_on_neighborhoods (F : TopCat.Sheaf (ModuleCat.{u} R) X) {U : Opens X}
    (s t : Sections F U)
    (h : ∀ x ∈ U, ∃ V : Opens X, ∃ hV : V ≤ U, x ∈ V ∧
      sectionRestrict F hV s = sectionRestrict F hV t) : s = t :=
  TopCat.Presheaf.IsSheaf.section_ext (F := F.1) F.property h

private theorem le_fiber_of_constant {W U V : Opens X} (f : supported R W U)
    (h : V ≤ U) (r : R) (hc : ∀ x : V, f.val ⟨x.val, h x.property⟩ = r) :
    V ≤ fiberOpen R W U f r := by
  intro x hx
  exact (mem_fiberOpen R W U f r x).2 ⟨h hx, hc ⟨x, hx⟩⟩

private theorem fiber_const {W U : Opens X} (f : supported R W U) (r : R)
    (x : fiberOpen R W U f r) : f.val ⟨x.val, fiberOpen_le R W U f r x.property⟩ = r := by
  obtain ⟨h, he⟩ := (mem_fiberOpen R W U f r x.val).1 x.property
  exact he

private theorem fiber_inf_eq_bot {W U : Opens X} (f : supported R W U) {r s : R} (h : r ≠ s) :
    fiberOpen R W U f r ⊓ fiberOpen R W U f s = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨_, hr⟩ := (mem_fiberOpen R W U f r x).1 hx.1
  obtain ⟨_, hs⟩ := (mem_fiberOpen R W U f s x).1 hx.2
  exact (h (hr.symm.trans hs)).elim

private theorem le_support_of_constant_ne_zero {W U V : Opens X} (f : supported R W U)
    (h : V ≤ U) {r : R} (hr : r ≠ 0)
    (hc : ∀ x : V, f.val ⟨x.val, h x.property⟩ = r) : V ≤ W :=
  (le_fiber_of_constant f h r hc).trans (fiberOpen_le_support_of_ne_zero R W U f hr)

variable (F : TopCat.Sheaf (ModuleCat.{u} R) X) (W : Opens X)

/-- On a nonzero fiber use the given section restricted to the fiber, scaled by
its value. On the zero fiber use zero, even when part of that fiber lies outside W. -/
private noncomputable def fiberValue (z : Sections F W) (U : Opens X)
    (f : supported R W U) (r : R) : Sections F (fiberOpen R W U f r) := by
  classical
  exact if h : r = 0 then 0 else
    r • sectionRestrict F (fiberOpen_le_support_of_ne_zero R W U f h) z

private theorem fiberValue_zero (z : Sections F W) (U : Opens X) (f : supported R W U) :
    fiberValue F W z U f 0 = 0 := by simp [fiberValue]

private theorem fiberValue_ne_zero (z : Sections F W) (U : Opens X) (f : supported R W U)
    {r : R} (hr : r ≠ 0) :
    fiberValue F W z U f r = r • sectionRestrict F
      (fiberOpen_le_support_of_ne_zero R W U f hr) z := by simp [fiberValue, hr]

private theorem fiberValue_compatible (z : Sections F W) (U : Opens X) (f : supported R W U) :
    TopCat.Presheaf.IsCompatible F.1 (fiberOpen R W U f) (fiberValue F W z U f) := by
  intro r s
  by_cases eq : r = s
  · subst s
    rfl
  · exact eq_on_empty F (fiber_inf_eq_bot f eq) _ _

private theorem existsUnique_assemble (z : Sections F W) (U : Opens X) (f : supported R W U) :
    ∃! t : Sections F U, ∀ r : R, sectionRestrict F (fiberOpen_le R W U f r) t =
      fiberValue F W z U f r :=
  F.existsUnique_gluing' (fiberOpen R W U f) U (fun r ↦ homOfLE (fiberOpen_le R W U f r))
    (iSup_fiberOpen R W U f).ge (fiberValue F W z U f) (fiberValue_compatible F W z U f)

/-- Glue the original local scalar multiples and zero to a section on `U`. -/
noncomputable def assemble (z : Sections F W) (U : Opens X) (f : supported R W U) : Sections F U :=
  Classical.choose (existsUnique_assemble F W z U f).exists

private theorem assemble_on_fiber (z : Sections F W) (U : Opens X) (f : supported R W U) (r : R) :
    sectionRestrict F (fiberOpen_le R W U f r) (assemble F W z U f) = fiberValue F W z U f r := by
  unfold assemble
  exact Classical.choose_spec (existsUnique_assemble F W z U f).exists r

/-- If the original supported function vanishes on an open, the assembled
section restricts to zero there. No inclusion in the support is required. -/
theorem assemble_on_zero (z : Sections F W) {U V : Opens X} (f : supported R W U) (h : V ≤ U)
    (hc : ∀ x : V, f.val ⟨x.val, h x.property⟩ = 0) :
    sectionRestrict F h (assemble F W z U f) = 0 := by
  let hv := le_fiber_of_constant f h 0 hc
  rw [← sectionRestrict_comp F (fiberOpen_le R W U f 0) hv, assemble_on_fiber,
    fiberValue_zero, map_zero]

/-- On an open inside the support on which the function is constant, the
assembled section equals the corresponding scalar multiple of the given section. -/
theorem assemble_on_constant (z : Sections F W) {U V : Opens X} (f : supported R W U)
    (h : V ≤ U) (hW : V ≤ W) (r : R) (hc : ∀ x : V, f.val ⟨x.val, h x.property⟩ = r) :
    sectionRestrict F h (assemble F W z U f) = r • sectionRestrict F hW z := by
  by_cases hr : r = 0
  · subst r
    rw [assemble_on_zero F W z f h hc, zero_smul]
  · let hv := le_fiber_of_constant f h r hc
    rw [← sectionRestrict_comp F (fiberOpen_le R W U f r) hv, assemble_on_fiber,
      fiberValue_ne_zero F W z U f hr, map_smul, sectionRestrict_comp]

private theorem assemble_restrict (z : Sections F W) {U V : Opens X} (h : V ≤ U)
    (f : supported R W U) :
    sectionRestrict F h (assemble F W z U f) = assemble F W z V (restrict R W h f) := by
  apply eq_on_neighborhoods F
  intro x hx
  let g := restrict R W h f
  let r := g.val ⟨x, hx⟩
  let T := fiberOpen R W V g r
  let hT : T ≤ V := fiberOpen_le R W V g r
  have hxt : x ∈ T := (mem_fiberOpen R W V g r x).2 ⟨hx, rfl⟩
  have hg (y : T) : g.val ⟨y.val, hT y.property⟩ = r := fiber_const g r y
  have hf (y : T) : f.val ⟨y.val, (hT.trans h) y.property⟩ = r := hg y
  refine ⟨T, hT, hxt, ?_⟩
  rw [sectionRestrict_comp]
  by_cases hr : r = 0
  · have hf0 : ∀ y : T, f.val ⟨y.val, (hT.trans h) y.property⟩ = 0 :=
      fun y ↦ (hf y).trans hr
    have hg0 : ∀ y : T, g.val ⟨y.val, hT y.property⟩ = 0 := fun y ↦ (hg y).trans hr
    rw [assemble_on_zero F W z f (hT.trans h) hf0, assemble_on_zero F W z g hT hg0]
  · let hTW := fiberOpen_le_support_of_ne_zero R W V g hr
    rw [assemble_on_constant F W z f (hT.trans h) hTW r hf,
      assemble_on_constant F W z g hT hTW r hg]

private theorem assemble_add (z : Sections F W) (U : Opens X) (f g : supported R W U) :
    assemble F W z U (f + g) = assemble F W z U f + assemble F W z U g := by
  apply eq_on_neighborhoods F
  intro x hx
  let r := f.val ⟨x, hx⟩
  let s := g.val ⟨x, hx⟩
  let T := fiberOpen R W U f r ⊓ fiberOpen R W U g s
  let hT : T ≤ U := inf_le_left.trans (fiberOpen_le R W U f r)
  have hxt : x ∈ T := ⟨(mem_fiberOpen R W U f r x).2 ⟨hx, rfl⟩,
    (mem_fiberOpen R W U g s x).2 ⟨hx, rfl⟩⟩
  have hf (y : T) : f.val ⟨y.val, hT y.property⟩ = r := fiber_const f r ⟨y.val, y.property.1⟩
  have hg (y : T) : g.val ⟨y.val, hT y.property⟩ = s := fiber_const g s ⟨y.val, y.property.2⟩
  have hfg (y : T) : (f + g).val ⟨y.val, hT y.property⟩ = r + s := by
    change f.val ⟨y.val, hT y.property⟩ + g.val ⟨y.val, hT y.property⟩ = r + s
    rw [hf, hg]
  refine ⟨T, hT, hxt, ?_⟩
  rw [map_add]
  by_cases hzero : r = 0 ∧ s = 0
  · have h1 : ∀ y : T, f.val ⟨y.val, hT y.property⟩ = 0 := fun y ↦ (hf y).trans hzero.1
    have h2 : ∀ y : T, g.val ⟨y.val, hT y.property⟩ = 0 := fun y ↦ (hg y).trans hzero.2
    have h3 : ∀ y : T, (f + g).val ⟨y.val, hT y.property⟩ = 0 := by
      intro y
      rw [hfg, hzero.1, hzero.2, add_zero]
    rw [assemble_on_zero F W z (f + g) hT h3, assemble_on_zero F W z f hT h1,
      assemble_on_zero F W z g hT h2, add_zero]
  · have hTW : T ≤ W := by
      by_cases hr : r = 0
      · exact le_support_of_constant_ne_zero g hT (fun hs ↦ hzero ⟨hr, hs⟩) hg
      · exact le_support_of_constant_ne_zero f hT hr hf
    rw [assemble_on_constant F W z (f + g) hT hTW (r + s) hfg,
      assemble_on_constant F W z f hT hTW r hf,
      assemble_on_constant F W z g hT hTW s hg, add_smul]

private theorem assemble_smul (z : Sections F W) (U : Opens X) (a : R) (f : supported R W U) :
    assemble F W z U (a • f) = a • assemble F W z U f := by
  apply eq_on_neighborhoods F
  intro x hx
  let r := f.val ⟨x, hx⟩
  let T := fiberOpen R W U f r
  let hT : T ≤ U := fiberOpen_le R W U f r
  have hxt : x ∈ T := (mem_fiberOpen R W U f r x).2 ⟨hx, rfl⟩
  have hf (y : T) : f.val ⟨y.val, hT y.property⟩ = r := fiber_const f r y
  have haf (y : T) : (a • f).val ⟨y.val, hT y.property⟩ = a * r := by
    change a * f.val ⟨y.val, hT y.property⟩ = a * r
    rw [hf]
  refine ⟨T, hT, hxt, ?_⟩
  rw [map_smul]
  by_cases hr : r = 0
  · have h1 : ∀ y : T, f.val ⟨y.val, hT y.property⟩ = 0 := fun y ↦ (hf y).trans hr
    have h2 : ∀ y : T, (a • f).val ⟨y.val, hT y.property⟩ = 0 := by
      intro y
      rw [haf, hr, mul_zero]
    rw [assemble_on_zero F W z (a • f) hT h2, assemble_on_zero F W z f hT h1, smul_zero]
  · let hTW := fiberOpen_le_support_of_ne_zero R W U f hr
    rw [assemble_on_constant F W z (a • f) hT hTW (a * r) haf,
      assemble_on_constant F W z f hT hTW r hf, mul_smul]

/-- The assembled section defines an actual morphism of module-valued sheaves. -/
noncomputable def reconstruct (z : Sections F W) : sheaf R W ⟶ F :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
      { toFun := assemble F W z U.unop
        map_add' := assemble_add F W z U.unop
        map_smul' := assemble_smul F W z U.unop }
     naturality := by
       intro U V h
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro f
       exact (assemble_restrict F W z (leOfHom h.unop) f).symm }⟩

/-- Evaluate an actual morphism at the original constant unit on W. -/
def evaluate (η : sheaf R W ⟶ F) : Sections F W := η.1.app (op W) (unitSection R W)

@[simp] theorem evaluate_id (W' : Opens X) :
    evaluate (sheaf R W') W' (𝟙 (sheaf R W')) = unitSection R W' := by
  rfl

@[simp] theorem evaluate_reconstruct (z : Sections F W) : evaluate F W (reconstruct F W z) = z := by
  change assemble F W z W (unitSection R W) = z
  have h := assemble_on_constant F W z (unitSection R W) (le_refl W) (le_refl W) 1 (fun _ ↦ rfl)
  simpa only [sectionRestrict_refl, one_smul] using h

private theorem naturality_section (η : sheaf R W ⟶ F) {U V : Opens X} (h : V ≤ U)
    (f : supported R W U) :
    sectionRestrict F h (η.1.app (op U) f) = η.1.app (op V) (restrict R W h f) :=
  (ConcreteCategory.congr_hom (η.1.naturality (homOfLE h).op) f).symm

@[simp] theorem reconstruct_evaluate (η : sheaf R W ⟶ F) : reconstruct F W (evaluate F W η) = η := by
  apply (TopCat.Sheaf.forget _ _).map_injective
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change assemble F W (evaluate F W η) U.unop f = η.1.app U f
  apply eq_on_neighborhoods F
  intro x hx
  let r := f.val ⟨x,hx⟩
  let T := fiberOpen R W U.unop f r
  let hT : T ≤ U.unop := fiberOpen_le R W U.unop f r
  have hxt : x ∈ T := (mem_fiberOpen R W U.unop f r x).2 ⟨hx,rfl⟩
  have hf (y : T) : f.val ⟨y.val,hT y.property⟩ = r := fiber_const f r y
  refine ⟨T, hT, hxt, ?_⟩
  rw [naturality_section F W η hT f]
  by_cases hr : r = 0
  · have hzero : ∀ y : T, f.val ⟨y.val,hT y.property⟩ = 0 := fun y ↦ (hf y).trans hr
    rw [assemble_on_zero F W (evaluate F W η) f hT hzero]
    have hres : restrict R W hT f = 0 := by
      apply Subtype.ext
      funext y
      exact hzero y
    rw [hres]
    exact (map_zero (η.1.app (op T)).hom).symm
  · let hTW := fiberOpen_le_support_of_ne_zero R W U.unop f hr
    rw [assemble_on_constant F W (evaluate F W η) f hT hTW r hf]
    have hres : restrict R W hT f = r • restrict R W hTW (unitSection R W) := by
      apply Subtype.ext
      funext y
      change f.val ⟨y.val,hT y.property⟩ = r * 1
      rw [hf,mul_one]
    rw [hres]
    change r • sectionRestrict F hTW (η.1.app (op W) (unitSection R W)) =
      (η.1.app (op T)).hom (r • restrict R W hTW (unitSection R W))
    exact (congrArg (r • ·) (naturality_section F W η hTW (unitSection R W))).trans
      ((η.1.app (op T)).hom.map_smul r (restrict R W hTW (unitSection R W))).symm

/-- The open extension-by-zero coefficient represents evaluation on its
original support open in the actual category of module-valued sheaves. -/
noncomputable def openFreeEquiv : (sheaf R W ⟶ F) ≃ Sections F W where
  toFun := evaluate F W
  invFun := reconstruct F W
  left_inv := reconstruct_evaluate F W
  right_inv := evaluate_reconstruct F W

/-- The forward map of the equivalence evaluates the original unit section. -/
@[simp] theorem openFreeEquiv_apply (η : sheaf R W ⟶ F) :
    openFreeEquiv F W η = η.1.app (op W) (unitSection R W) := by
  rfl

/-- The inverse of the equivalence is the sheaf morphism reconstructed by gluing. -/
@[simp] theorem openFreeEquiv_symm_apply (z : Sections F W) :
    (openFreeEquiv F W).symm z = reconstruct F W z := by
  rfl

/-- The reconstructed morphism acts on an actual section by the assembled section. -/
@[simp] theorem reconstruct_app (z : Sections F W) (U : Opens X) (f : supported R W U) :
    (reconstruct F W z).1.app (op U) f = assemble F W z U f := by
  rfl

/-- The equivalence is natural in the actual target sheaf morphism. -/
theorem openFreeEquiv_natural {G : TopCat.Sheaf (ModuleCat.{u} R) X}
    (η : sheaf R W ⟶ F) (g : F ⟶ G) :
    openFreeEquiv G W (η ≫ g) = g.1.app (op W) (openFreeEquiv F W η) := by
  change evaluate G W (η ≫ g) = g.1.app (op W) (evaluate F W η)
  rfl

/-- Precomposing with the literal support inclusion corresponds to restricting the
original section from the larger open to the smaller one. -/
theorem openFreeEquiv_natural_open {V : Opens X} (h : W ≤ V) (η : sheaf R V ⟶ F) :
    openFreeEquiv F W (supportInclusion R h ≫ η) =
      sectionRestrict F h (openFreeEquiv F V η) := by
  change η.1.app (op W) ((supportInclusion R h).1.app (op W) (unitSection R W)) =
    sectionRestrict F h (η.1.app (op V) (unitSection R V))
  rw [supportInclusion_unit]
  exact (naturality_section F V η h (unitSection R V)).symm

end HigherToposTheory.OpenExtensionByZero

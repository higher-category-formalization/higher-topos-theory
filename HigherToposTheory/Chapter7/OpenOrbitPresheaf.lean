module

public import HigherToposTheory.Chapter7.CompactOrbitTests
public import HigherToposTheory.Chapter7.DiscreteActionFiniteStages
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Open-orbit morphisms and fixed-point presheaves for continuous discrete actions

For the ordinary continuous-discrete action layer of
[HTT Remark 7.1.6.14, IAS April 2017, p. 716](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
we identify actual `G`-equivariant morphisms `G/U ⟶ G/V` between coset orbits (including genuinely
conjugate, non-included, non-normal subgroups `U, V ≤ G`), compute their composition and their
contravariant induced maps on fixed points `X^V → X^U`, and prove that the open-orbit fixed-point
presheaf functor (equivalently, the restricted Yoneda functor on the category of open orbits of `G`)
is fully faithful on continuous discrete `G`-sets.

This formalizes the varying-open-subgroup functoriality and full-faithfulness recovery at the
ordinary-category level; it does not claim that every presheaf on open orbits arises from a
continuous `G`-set or establish the full ∞-topos equivalence of Remark 7.1.6.14.
-/

@[expose] public section

open CategoryTheory Opposite Set
open HigherToposTheory.CompactOrbitTests
open HigherToposTheory.FiniteInvariantStages
open scoped HigherToposTheory.WielandProfiniteSite

universe u

namespace HigherToposTheory.OpenOrbitPresheaf

section OrbitMorphisms

variable {G : Type u} [Group G]

/-- The `U`-fixed points of a `G`-action functor `A : SingleObj G ⥤ Type u`. -/
abbrev FixedPoints (A : SingleObj G ⥤ Type u) (U : Subgroup G) : Type u :=
  {x : Carrier A // ∀ g ∈ U, CompactOrbitTests.act A g x = x}

theorem act_one (A : SingleObj G ⥤ Type u) (x : Carrier A) :
    CompactOrbitTests.act A 1 x = x :=
  ConcreteCategory.congr_hom (A.map_id (SingleObj.star G)) x

@[simp]
theorem orbitFunctor_map_mk (U : Subgroup G) (g h : G) :
    CompactOrbitTests.act (orbitFunctor U) g (QuotientGroup.mk h) = QuotientGroup.mk (g * h) :=
  rfl

/-- A coset `gV ∈ G/V` is fixed by the left action of `U` if and only if `g⁻¹ U g ≤ V`. -/
theorem orbitFunctor_fixed_mk_iff (U V : Subgroup G) (g : G) :
    (∀ u ∈ U, CompactOrbitTests.act (orbitFunctor V) u (QuotientGroup.mk g) = QuotientGroup.mk g) ↔
      ∀ u ∈ U, g⁻¹ * u * g ∈ V := by
  constructor
  · intro h u hu
    have heq : (QuotientGroup.mk g : G ⧸ V) = QuotientGroup.mk (u * g) := (h u hu).symm
    have hmem : g⁻¹ * (u * g) ∈ V := QuotientGroup.eq.mp heq
    rwa [← mul_assoc] at hmem
  · intro h u hu
    change (QuotientGroup.mk (u * g) : G ⧸ V) = QuotientGroup.mk g
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact h u hu

/-- `G`-equivariant morphisms `G/U ⟶ G/V` correspond bijectively to `U`-fixed cosets in `G/V`. -/
def orbitHomEquivFixedCoset (U V : Subgroup G) :
    (orbitFunctor U ⟶ orbitFunctor V) ≃ FixedPoints (orbitFunctor V) U :=
  orbitRepresentable U (orbitFunctor V)

/-- Two equivariant orbit morphisms `G/U ⟶ G/V` are equal if and only if they agree on `1 · U`. -/
theorem orbitHom_ext {U V : Subgroup G} {η₁ η₂ : orbitFunctor U ⟶ orbitFunctor V}
    (h : η₁.app (SingleObj.star G) (QuotientGroup.mk 1) =
      η₂.app (SingleObj.star G) (QuotientGroup.mk 1)) :
    η₁ = η₂ :=
  (orbitRepresentable U (orbitFunctor V)).injective (Subtype.ext h)

/-- The `G`-equivariant orbit morphism `G/U ⟶ G/V` sending `hU ↦ (h * g)V`, for any `g : G`
satisfying `g⁻¹ U g ≤ V` (no normality or inclusion hypothesis on `U, V`). -/
def orbitHomOfConj (U V : Subgroup G) (g : G) (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V) :
    orbitFunctor U ⟶ orbitFunctor V :=
  (orbitRepresentable U (orbitFunctor V)).symm
    ⟨QuotientGroup.mk g, (orbitFunctor_fixed_mk_iff U V g).mpr hg⟩

@[simp]
theorem orbitHomOfConj_apply (U V : Subgroup G) (g : G) (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V) (h : G) :
    (orbitHomOfConj U V g hg).app (SingleObj.star G) (QuotientGroup.mk h) =
      QuotientGroup.mk (h * g) :=
  rfl

@[simp]
theorem orbitHomOfConj_mk_one (U V : Subgroup G) (g : G) (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V) :
    (orbitHomOfConj U V g hg).app (SingleObj.star G) (QuotientGroup.mk 1) =
      QuotientGroup.mk g := by
  rw [orbitHomOfConj_apply, one_mul]

/-- Two coset-defined orbit morphisms are equal if and only if their base cosets in `G/V` agree. -/
theorem orbitHomOfConj_eq_iff {U V : Subgroup G} (g₁ g₂ : G)
    (h₁ : ∀ u ∈ U, g₁⁻¹ * u * g₁ ∈ V) (h₂ : ∀ u ∈ U, g₂⁻¹ * u * g₂ ∈ V) :
    orbitHomOfConj U V g₁ h₁ = orbitHomOfConj U V g₂ h₂ ↔
      (QuotientGroup.mk g₁ : G ⧸ V) = QuotientGroup.mk g₂ := by
  constructor
  · intro h
    have h1 := congrArg (fun φ : orbitFunctor U ⟶ orbitFunctor V =>
      φ.app (SingleObj.star G) (QuotientGroup.mk 1)) h
    rw [orbitHomOfConj_mk_one, orbitHomOfConj_mk_one] at h1
    exact h1
  · intro h
    apply orbitHom_ext
    rw [orbitHomOfConj_mk_one, orbitHomOfConj_mk_one]
    exact h

/-- Two coset-defined orbit morphisms are equal if and only if `g₁⁻¹ * g₂ ∈ V`. -/
theorem orbitHomOfConj_eq_iff_mem {U V : Subgroup G} (g₁ g₂ : G)
    (h₁ : ∀ u ∈ U, g₁⁻¹ * u * g₁ ∈ V) (h₂ : ∀ u ∈ U, g₂⁻¹ * u * g₂ ∈ V) :
    orbitHomOfConj U V g₁ h₁ = orbitHomOfConj U V g₂ h₂ ↔ g₁⁻¹ * g₂ ∈ V :=
  (orbitHomOfConj_eq_iff g₁ g₂ h₁ h₂).trans QuotientGroup.eq

/-- If an equivariant morphism `η : G/U ⟶ G/V` sends `1 · U` to `gV`, then `g⁻¹ U g ≤ V`. -/
theorem conj_mem_of_orbitHom_mk_one {U V : Subgroup G} (η : orbitFunctor U ⟶ orbitFunctor V)
    {g : G} (hg : η.app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk g) :
    ∀ u ∈ U, g⁻¹ * u * g ∈ V := by
  have hfixed := (orbitRepresentable U (orbitFunctor V) η).2
  rw [← orbitFunctor_fixed_mk_iff]
  intro u hu
  have hu' := hfixed u hu
  change CompactOrbitTests.act (orbitFunctor V) u (η.app (SingleObj.star G) (QuotientGroup.mk 1)) =
    η.app (SingleObj.star G) (QuotientGroup.mk 1) at hu'
  rwa [hg] at hu'

/-- Every equivariant orbit morphism `η : G/U ⟶ G/V` with `η(1 · U) = gV` is `orbitHomOfConj`
for `g`. -/
theorem orbitHom_eq_orbitHomOfConj {U V : Subgroup G} (η : orbitFunctor U ⟶ orbitFunctor V)
    {g : G} (hg : η.app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk g) :
    η = orbitHomOfConj U V g (conj_mem_of_orbitHom_mk_one η hg) := by
  apply orbitHom_ext
  rw [hg, orbitHomOfConj_mk_one]

/-- Formula for any equivariant orbit morphism on an arbitrary coset `hU`. -/
theorem orbitHom_apply_of_mk_one {U V : Subgroup G} (η : orbitFunctor U ⟶ orbitFunctor V)
    {g : G} (hg : η.app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk g) (h : G) :
    η.app (SingleObj.star G) (QuotientGroup.mk h) = QuotientGroup.mk (h * g) := by
  rw [orbitHom_eq_orbitHomOfConj η hg, orbitHomOfConj_apply]

/-- There exists a `G`-equivariant morphism `G/U ⟶ G/V` if and only if some conjugate `g⁻¹ U g`
is contained in `V`. -/
theorem nonempty_orbitHom_iff (U V : Subgroup G) :
    Nonempty (orbitFunctor U ⟶ orbitFunctor V) ↔ ∃ g : G, ∀ u ∈ U, g⁻¹ * u * g ∈ V := by
  constructor
  · rintro ⟨η⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (η.app (SingleObj.star G) (QuotientGroup.mk 1))
    exact ⟨g, conj_mem_of_orbitHom_mk_one η hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨orbitHomOfConj U V g hg⟩

/-- The identity orbit morphism corresponds to the identity coset `1 · U`. -/
theorem orbitHomOfConj_one (U : Subgroup G) :
    orbitHomOfConj U U 1 (fun u hu => by simpa using hu) = 𝟙 (orbitFunctor U) := by
  apply orbitHom_ext
  rw [orbitHomOfConj_mk_one]
  rfl

/-- Composition of coset-defined orbit morphisms multiplies the representing group elements:
`(hU ↦ (h g₁)V)` followed by `(kV ↦ (k g₂)W)` is `(hU ↦ (h (g₁ g₂))W)`. -/
theorem orbitHomOfConj_comp {U V W : Subgroup G} (g₁ g₂ : G)
    (h₁ : ∀ u ∈ U, g₁⁻¹ * u * g₁ ∈ V) (h₂ : ∀ v ∈ V, g₂⁻¹ * v * g₂ ∈ W) :
    orbitHomOfConj U V g₁ h₁ ≫ orbitHomOfConj V W g₂ h₂ =
      orbitHomOfConj U W (g₁ * g₂) (fun u hu => by
        have hv : g₂⁻¹ * (g₁⁻¹ * u * g₁) * g₂ ∈ W := h₂ _ (h₁ u hu)
        simpa [mul_inv_rev, mul_assoc] using hv) := by
  apply orbitHom_ext
  have h1 : (orbitHomOfConj U V g₁ h₁).app (SingleObj.star G) (QuotientGroup.mk 1) =
      QuotientGroup.mk g₁ := orbitHomOfConj_mk_one U V g₁ h₁
  have h2 : (orbitHomOfConj V W g₂ h₂).app (SingleObj.star G) (QuotientGroup.mk g₁) =
      QuotientGroup.mk (g₁ * g₂) := orbitHomOfConj_apply V W g₂ h₂ g₁
  have h3 := orbitHomOfConj_mk_one U W (g₁ * g₂) (fun u hu => by
    have hv : g₂⁻¹ * (g₁⁻¹ * u * g₁) * g₂ ∈ W := h₂ _ (h₁ u hu)
    simpa [mul_inv_rev, mul_assoc] using hv)
  exact ((congrArg ((orbitHomOfConj V W g₂ h₂).app (SingleObj.star G)) h1).trans h2).trans h3.symm

/-- Composition of arbitrary equivariant orbit morphisms evaluated at the base coset `1 · U`. -/
theorem orbitHom_comp_mk_one {U V W : Subgroup G}
    (η₁ : orbitFunctor U ⟶ orbitFunctor V) (η₂ : orbitFunctor V ⟶ orbitFunctor W)
    {g₁ g₂ : G}
    (h₁ : η₁.app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk g₁)
    (h₂ : η₂.app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk g₂) :
    (η₁ ≫ η₂).app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk (g₁ * g₂) := by
  rw [orbitHom_eq_orbitHomOfConj η₁ h₁, orbitHom_eq_orbitHomOfConj η₂ h₂,
    orbitHomOfConj_comp, orbitHomOfConj_mk_one]

/-- The canonical projection `G/U ⟶ G/V` induced by a subgroup inclusion `U ≤ V`. -/
def orbitHomOfLE {U V : Subgroup G} (h : U ≤ V) : orbitFunctor U ⟶ orbitFunctor V :=
  orbitHomOfConj U V 1 (fun u hu => by simpa using h hu)

@[simp]
theorem orbitHomOfLE_apply {U V : Subgroup G} (h : U ≤ V) (k : G) :
    (orbitHomOfLE h).app (SingleObj.star G) (QuotientGroup.mk k) = QuotientGroup.mk k := by
  rw [orbitHomOfLE, orbitHomOfConj_apply, mul_one]

/-- A conjugacy relation `V = g⁻¹ U g` induces an isomorphism of orbits `G/U ≅ G/V`
sending `hU ↦ (h * g)V` with inverse `kV ↦ (k * g⁻¹)U`. -/
def orbitIsoOfConj (U V : Subgroup G) (g : G) (hg : ∀ u, u ∈ U ↔ g⁻¹ * u * g ∈ V) :
    orbitFunctor U ≅ orbitFunctor V where
  hom := orbitHomOfConj U V g (fun u hu => (hg u).mp hu)
  inv := orbitHomOfConj V U g⁻¹ (fun v hv => by
    have hmem : g * v * g⁻¹ ∈ U := (hg (g * v * g⁻¹)).mpr (by simpa [mul_assoc] using hv)
    simpa [inv_inv] using hmem)
  hom_inv_id := by
    rw [orbitHomOfConj_comp]
    apply orbitHom_ext
    rw [orbitHomOfConj_mk_one, mul_inv_cancel]
    rfl
  inv_hom_id := by
    rw [orbitHomOfConj_comp]
    apply orbitHom_ext
    rw [orbitHomOfConj_mk_one, inv_mul_cancel]
    rfl

end OrbitMorphisms

section FixedPointAction

variable {G : Type u} [Group G]

/-- The contravariant map `A^V → A^U` on fixed points induced by an equivariant orbit morphism
`η : G/U ⟶ G/V` via precomposition under `orbitRepresentable`. -/
def fixedPointsMap (A : SingleObj G ⥤ Type u) {U V : Subgroup G}
    (η : orbitFunctor U ⟶ orbitFunctor V) : FixedPoints A V → FixedPoints A U :=
  fun x => orbitRepresentable U A (η ≫ (orbitRepresentable V A).symm x)

/-- If `η : G/U ⟶ G/V` sends `1 · U ↦ gV`, then its induced map on fixed points `A^V → A^U`
acts by `x ↦ g · x`. -/
theorem fixedPointsMap_val_of_mk_one (A : SingleObj G ⥤ Type u) {U V : Subgroup G}
    (η : orbitFunctor U ⟶ orbitFunctor V) {g : G}
    (hg : η.app (SingleObj.star G) (QuotientGroup.mk 1) = QuotientGroup.mk g)
    (x : FixedPoints A V) :
    (fixedPointsMap A η x).val = CompactOrbitTests.act A g x.val := by
  change ((orbitRepresentable V A).symm x).app (SingleObj.star G)
    (η.app (SingleObj.star G) (QuotientGroup.mk 1)) = CompactOrbitTests.act A g x.val
  rw [hg]
  rfl

@[simp]
theorem fixedPointsMap_orbitHomOfConj_val (A : SingleObj G ⥤ Type u) {U V : Subgroup G}
    (g : G) (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V) (x : FixedPoints A V) :
    (fixedPointsMap A (orbitHomOfConj U V g hg) x).val = CompactOrbitTests.act A g x.val :=
  fixedPointsMap_val_of_mk_one A (orbitHomOfConj U V g hg) (orbitHomOfConj_mk_one U V g hg) x

@[simp]
theorem fixedPointsMap_orbitHomOfLE_val (A : SingleObj G ⥤ Type u) {U V : Subgroup G}
    (h : U ≤ V) (x : FixedPoints A V) :
    (fixedPointsMap A (orbitHomOfLE h) x).val = x.val := by
  rw [orbitHomOfLE, fixedPointsMap_orbitHomOfConj_val, act_one]

@[simp]
theorem fixedPointsMap_id (A : SingleObj G ⥤ Type u) (U : Subgroup G) (x : FixedPoints A U) :
    fixedPointsMap A (𝟙 (orbitFunctor U)) x = x := by
  dsimp only [fixedPointsMap]
  rw [Category.id_comp, Equiv.apply_symm_apply]

theorem fixedPointsMap_comp (A : SingleObj G ⥤ Type u) {U V W : Subgroup G}
    (η₁ : orbitFunctor U ⟶ orbitFunctor V) (η₂ : orbitFunctor V ⟶ orbitFunctor W)
    (x : FixedPoints A W) :
    fixedPointsMap A (η₁ ≫ η₂) x = fixedPointsMap A η₁ (fixedPointsMap A η₂ x) := by
  dsimp only [fixedPointsMap]
  rw [Category.assoc, Equiv.symm_apply_apply]

/-- An equivariant map `f : A ⟶ B` restricts to a map on `U`-fixed points `A^U → B^U`. -/
def fixedPointsMapHom {A B : SingleObj G ⥤ Type u} (f : A ⟶ B) (U : Subgroup G) :
    FixedPoints A U → FixedPoints B U :=
  fun x => ⟨f.app (SingleObj.star G) x.val, fun g hg =>
    ((f.naturality_apply (X := SingleObj.star G) (Y := SingleObj.star G) g x.val).symm).trans
      (congrArg (f.app (SingleObj.star G)) (x.2 g hg))⟩

@[simp]
theorem fixedPointsMapHom_val {A B : SingleObj G ⥤ Type u} (f : A ⟶ B) (U : Subgroup G)
    (x : FixedPoints A U) :
    (fixedPointsMapHom f U x).val = f.app (SingleObj.star G) x.val :=
  rfl

/-- Fixed-point maps induced by equivariant morphisms `f : A ⟶ B` commute with the contravariant
action of every orbit morphism `η : G/U ⟶ G/V`. -/
theorem fixedPointsMap_natural {A B : SingleObj G ⥤ Type u} (f : A ⟶ B) {U V : Subgroup G}
    (η : orbitFunctor U ⟶ orbitFunctor V) (x : FixedPoints A V) :
    fixedPointsMap B η (fixedPointsMapHom f V x) = fixedPointsMapHom f U (fixedPointsMap A η x) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (η.app (SingleObj.star G) (QuotientGroup.mk 1))
  apply Subtype.ext
  rw [fixedPointsMap_val_of_mk_one B η hg.symm, fixedPointsMapHom_val,
    fixedPointsMapHom_val, fixedPointsMap_val_of_mk_one A η hg.symm]
  exact (f.naturality_apply (X := SingleObj.star G) (Y := SingleObj.star G) g x.val).symm

end FixedPointAction

section OpenOrbitCategory

/-- An object of the category of open orbits of `G`, representing the transitive continuous
`G`-set `G/U` for an open subgroup `U ≤ G`. Wrapped as a structure so its category structure
of all `G`-equivariant orbit morphisms does not clash with the inclusion preorder on
`OpenSubgroup G`. -/
structure OpenOrbit (G : Type u) [Group G] [TopologicalSpace G] : Type u where
  /-- The underlying open subgroup `U ≤ G`. -/
  subgroup : OpenSubgroup G

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The small category of open orbits `G/U` of `G` and all `G`-equivariant orbit morphisms
`G/U ⟶ G/V`. -/
instance : SmallCategory (OpenOrbit G) where
  Hom U V := orbitFunctor U.subgroup.toSubgroup ⟶ orbitFunctor V.subgroup.toSubgroup
  id U := 𝟙 (orbitFunctor U.subgroup.toSubgroup)
  comp f g := f ≫ g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- Construct a morphism in `OpenOrbit G` from `g : G` with `g⁻¹ U g ≤ V`. -/
def OpenOrbit.homOfConj {U V : OpenOrbit G} (g : G)
    (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup) : U ⟶ V :=
  orbitHomOfConj U.subgroup.toSubgroup V.subgroup.toSubgroup g hg

/-- Construct a morphism in `OpenOrbit G` from an inclusion `U ≤ V` of open subgroups. -/
def OpenOrbit.homOfLE {U V : OpenOrbit G} (h : U.subgroup ≤ V.subgroup) : U ⟶ V :=
  orbitHomOfLE h

/-- Construct an isomorphism in `OpenOrbit G` from a conjugacy `V = g⁻¹ U g`. -/
def OpenOrbit.isoOfConj (U V : OpenOrbit G) (g : G)
    (hg : ∀ u, u ∈ U.subgroup ↔ g⁻¹ * u * g ∈ V.subgroup) : U ≅ V where
  hom := (orbitIsoOfConj U.subgroup.toSubgroup V.subgroup.toSubgroup g hg).hom
  inv := (orbitIsoOfConj U.subgroup.toSubgroup V.subgroup.toSubgroup g hg).inv
  hom_inv_id := (orbitIsoOfConj U.subgroup.toSubgroup V.subgroup.toSubgroup g hg).hom_inv_id
  inv_hom_id := (orbitIsoOfConj U.subgroup.toSubgroup V.subgroup.toSubgroup g hg).inv_hom_id

theorem OpenOrbit.homOfConj_comp {U V W : OpenOrbit G} (g₁ g₂ : G)
    (h₁ : ∀ u ∈ U.subgroup, g₁⁻¹ * u * g₁ ∈ V.subgroup)
    (h₂ : ∀ v ∈ V.subgroup, g₂⁻¹ * v * g₂ ∈ W.subgroup) :
    OpenOrbit.homOfConj g₁ h₁ ≫ OpenOrbit.homOfConj g₂ h₂ =
      OpenOrbit.homOfConj (U := U) (V := W) (g₁ * g₂) (fun u hu => by
        have hv : g₂⁻¹ * (g₁⁻¹ * u * g₁) * g₂ ∈ W.subgroup := h₂ _ (h₁ u hu)
        simpa [mul_inv_rev, mul_assoc] using hv) :=
  orbitHomOfConj_comp g₁ g₂ h₁ h₂

/-- The open-orbit fixed-point presheaf `U ↦ X^U` of a continuous discrete `G`-set `X`, with
contravariant action of every equivariant orbit morphism `G/U ⟶ G/V`. -/
def openOrbitFixedPointsObj (X : (discreteContinuous G).FullSubcategory) :
    (OpenOrbit G)ᵒᵖ ⥤ Type u where
  obj U := FixedPoints X.obj U.unop.subgroup.toSubgroup
  map η := ↾(fixedPointsMap X.obj η.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    exact fixedPointsMap_id X.obj U.unop.subgroup.toSubgroup x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact fixedPointsMap_comp X.obj g.unop f.unop x

@[simp]
theorem openOrbitFixedPointsObj_map_val (X : (discreteContinuous G).FullSubcategory)
    {U V : OpenOrbit G} (g : G) (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup)
    (x : FixedPoints X.obj V.subgroup.toSubgroup) :
    ((openOrbitFixedPointsObj X).map (OpenOrbit.homOfConj (U := U) (V := V) g hg).op x).val =
      CompactOrbitTests.act X.obj g x.val :=
  fixedPointsMap_orbitHomOfConj_val X.obj g hg x

/-- The open-orbit fixed-point presheaf functor from continuous discrete `G`-sets to presheaves
on `OpenOrbit G`. -/
def openOrbitFixedPoints (G : Type u) [Group G] [TopologicalSpace G] :
    (discreteContinuous G).FullSubcategory ⥤ (OpenOrbit G)ᵒᵖ ⥤ Type u where
  obj := openOrbitFixedPointsObj
  map f :=
    { app := fun U => ↾(fixedPointsMapHom f.hom U.unop.subgroup.toSubgroup)
      naturality := fun U V η => by
        apply ConcreteCategory.hom_ext
        intro x
        exact (fixedPointsMap_natural f.hom η.unop x).symm }
  map_id _ := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp _ _ := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl

@[simp]
theorem openOrbitFixedPoints_map_app_val
    {X Y : (discreteContinuous G).FullSubcategory} (f : X ⟶ Y)
    (U : OpenOrbit G) (x : FixedPoints X.obj U.subgroup.toSubgroup) :
    (((openOrbitFixedPoints G).map f).app (op U) x).val = f.hom.app (SingleObj.star G) x.val :=
  rfl

variable [ContinuousMul G]

/-- The open orbit `G/U` regarded as an object of the category of continuous discrete `G`-sets. -/
def openOrbitObj (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (U : OpenOrbit G) : (discreteContinuous G).FullSubcategory :=
  ⟨orbitFunctor U.subgroup.toSubgroup,
    continuous_orbitFunctor U.subgroup.toSubgroup U.subgroup.isOpen⟩

/-- The full inclusion of open orbits into continuous discrete `G`-sets. -/
def openOrbitInclusion (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    OpenOrbit G ⥤ (discreteContinuous G).FullSubcategory where
  obj := openOrbitObj G
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of open orbits into continuous discrete `G`-sets is fully faithful. -/
def fullyFaithful_openOrbitInclusion (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    (openOrbitInclusion G).FullyFaithful where
  preimage f := f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The restricted Yoneda functor sending a continuous discrete `G`-set `X` to the presheaf
`U ↦ Hom_G(G/U, X)` on the category of open orbits of `G`. -/
abbrev openOrbitYoneda (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    (discreteContinuous G).FullSubcategory ⥤ (OpenOrbit G)ᵒᵖ ⥤ Type u :=
  Presheaf.restrictedYoneda (openOrbitInclusion G)

/-- For each continuous discrete `G`-set `X`, evaluation at the base coset `1 · U` gives a natural
isomorphism of presheaves `Hom_G(G/–, X) ≅ X^(–)` on `OpenOrbit G`. -/
def openOrbitYonedaObjIsoFixedPoints (X : (discreteContinuous G).FullSubcategory) :
    (openOrbitYoneda G).obj X ≅ (openOrbitFixedPoints G).obj X :=
  NatIso.ofComponents
    (fun U =>
      { hom := ↾(fun φ => orbitRepresentable U.unop.subgroup.toSubgroup X.obj φ.hom)
        inv := ↾(fun x => ObjectProperty.homMk
          ((orbitRepresentable U.unop.subgroup.toSubgroup X.obj).symm x))
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro φ
          apply ObjectProperty.hom_ext
          exact (orbitRepresentable U.unop.subgroup.toSubgroup X.obj).symm_apply_apply φ.hom
        inv_hom_id := by
          apply ConcreteCategory.hom_ext
          intro x
          exact (orbitRepresentable U.unop.subgroup.toSubgroup X.obj).apply_symm_apply x })
    (fun {U V} η => by
      apply ConcreteCategory.hom_ext
      intro φ
      let η' : orbitFunctor V.unop.subgroup.toSubgroup ⟶ orbitFunctor U.unop.subgroup.toSubgroup :=
        η.unop
      let φ' : orbitFunctor U.unop.subgroup.toSubgroup ⟶ X.obj := φ.hom
      change orbitRepresentable V.unop.subgroup.toSubgroup X.obj (η' ≫ φ') =
        orbitRepresentable V.unop.subgroup.toSubgroup X.obj
          (η' ≫ (orbitRepresentable U.unop.subgroup.toSubgroup X.obj).symm
            (orbitRepresentable U.unop.subgroup.toSubgroup X.obj φ'))
      rw [Equiv.symm_apply_apply])

/-- The restricted Yoneda functor on open orbits is naturally isomorphic to the open-orbit
fixed-point presheaf functor. -/
def openOrbitYonedaIsoFixedPoints (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    openOrbitYoneda G ≅ openOrbitFixedPoints G :=
  NatIso.ofComponents (fun X => openOrbitYonedaObjIsoFixedPoints X) (fun {X Y} f => by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro φ
    rfl)

end OpenOrbitCategory

section FullFaithfulness

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The point stabilizer of `x` in a `G`-action functor `A`, as a subgroup of `G`. -/
def stabilizerSubgroup (A : SingleObj G ⥤ Type u) (x : Carrier A) : Subgroup G where
  carrier := {g : G | CompactOrbitTests.act A g x = x}
  one_mem' := act_one A x
  mul_mem' {a b} ha hb := by
    change CompactOrbitTests.act A (a * b) x = x
    rw [CompactOrbitTests.act_mul, hb, ha]
  inv_mem' {a} ha := by
    change CompactOrbitTests.act A a⁻¹ x = x
    calc
      CompactOrbitTests.act A a⁻¹ x = CompactOrbitTests.act A a⁻¹ (CompactOrbitTests.act A a x) :=
        congrArg (CompactOrbitTests.act A a⁻¹) ha.symm
      _ = CompactOrbitTests.act A (a⁻¹ * a) x := (CompactOrbitTests.act_mul A a⁻¹ a x).symm
      _ = x := by rw [inv_mul_cancel, act_one]

/-- Every point of a continuous discrete `G`-set has an open stabilizer subgroup. -/
def stabilizerOpenSubgroup (X : (discreteContinuous G).FullSubcategory) (x : Carrier X.obj) :
    OpenSubgroup G where
  toSubgroup := stabilizerSubgroup X.obj x
  isOpen' := by
    let : TopologicalSpace (Carrier X.obj) := ⊥
    let : DiscreteTopology (Carrier X.obj) := ⟨rfl⟩
    exact (isOpen_discrete ({x} : Set (Carrier X.obj))).preimage (X.property x)

/-- The open orbit `G / Stab_G(x)` associated to a point `x` of a continuous discrete `G`-set. -/
def stabilizerOrbit (X : (discreteContinuous G).FullSubcategory) (x : Carrier X.obj) :
    OpenOrbit G :=
  ⟨stabilizerOpenSubgroup X x⟩

@[simp]
theorem mem_stabilizerOrbit_iff (X : (discreteContinuous G).FullSubcategory) (x : Carrier X.obj)
    (g : G) :
    g ∈ (stabilizerOrbit X x).subgroup ↔ CompactOrbitTests.act X.obj g x = x :=
  Iff.rfl

/-- Stabilizers along an orbit are conjugate: `Stab_G(g · x) = g · Stab_G(x) · g⁻¹`. -/
theorem stabilizerOrbit_act_iff (X : (discreteContinuous G).FullSubcategory)
    (g : G) (x : Carrier X.obj) (u : G) :
    u ∈ (stabilizerOrbit X (CompactOrbitTests.act X.obj g x)).subgroup ↔
      g⁻¹ * u * g ∈ (stabilizerOrbit X x).subgroup := by
  simp only [mem_stabilizerOrbit_iff]
  constructor
  · intro h
    calc
      CompactOrbitTests.act X.obj (g⁻¹ * u * g) x
          = CompactOrbitTests.act X.obj g⁻¹
              (CompactOrbitTests.act X.obj u (CompactOrbitTests.act X.obj g x)) := by
            rw [mul_assoc, CompactOrbitTests.act_mul, CompactOrbitTests.act_mul]
      _ = CompactOrbitTests.act X.obj g⁻¹ (CompactOrbitTests.act X.obj g x) :=
            congrArg (CompactOrbitTests.act X.obj g⁻¹) h
      _ = CompactOrbitTests.act X.obj (g⁻¹ * g) x := (CompactOrbitTests.act_mul X.obj g⁻¹ g x).symm
      _ = x := by rw [inv_mul_cancel, act_one]
  · intro h
    calc
      CompactOrbitTests.act X.obj u (CompactOrbitTests.act X.obj g x)
          = CompactOrbitTests.act X.obj (u * g) x := (CompactOrbitTests.act_mul X.obj u g x).symm
      _ = CompactOrbitTests.act X.obj (g * (g⁻¹ * u * g)) x := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = CompactOrbitTests.act X.obj g (CompactOrbitTests.act X.obj (g⁻¹ * u * g) x) :=
            CompactOrbitTests.act_mul X.obj g (g⁻¹ * u * g) x
      _ = CompactOrbitTests.act X.obj g x := congrArg (CompactOrbitTests.act X.obj g) h

/-- The canonical conjugate orbit isomorphism `G / Stab_G(g · x) ≅ G / Stab_G(x)` sending
`1 · Stab_G(g · x) ↦ g · Stab_G(x)`. -/
def stabilizerConjIso (X : (discreteContinuous G).FullSubcategory) (g : G) (x : Carrier X.obj) :
    stabilizerOrbit X (CompactOrbitTests.act X.obj g x) ≅ stabilizerOrbit X x :=
  OpenOrbit.isoOfConj _ _ g (stabilizerOrbit_act_iff X g x)

/-- The `G`-action on any point `x` of a continuous discrete `G`-set `X` is recovered directly from
the contravariant functoriality of the open-orbit fixed-point presheaf on the conjugate orbit
isomorphism `G / Stab_G(g · x) ≅ G / Stab_G(x)`. -/
theorem act_eq_openOrbitFixedPoints_map (X : (discreteContinuous G).FullSubcategory)
    (g : G) (x : Carrier X.obj) :
    CompactOrbitTests.act X.obj g x =
      (((openOrbitFixedPoints G).obj X).map (stabilizerConjIso X g x).hom.op
        ⟨x, fun _ h => h⟩).val :=
  (fixedPointsMap_orbitHomOfConj_val X.obj
    (U := (stabilizerOrbit X (CompactOrbitTests.act X.obj g x)).subgroup.toSubgroup)
    (V := (stabilizerOrbit X x).subgroup.toSubgroup)
    g (fun u hu => (stabilizerOrbit_act_iff X g x u).mp hu) ⟨x, fun _ h => h⟩).symm

variable {X Y : (discreteContinuous G).FullSubcategory}

/-- Recover the underlying function `X → Y` from a natural transformation of open-orbit
fixed-point presheaves by evaluating each `x ∈ X` at its open stabilizer orbit `G / Stab_G(x)`. -/
def recoverFun (α : (openOrbitFixedPoints G).obj X ⟶ (openOrbitFixedPoints G).obj Y)
    (x : Carrier X.obj) : Carrier Y.obj :=
  (α.app (op (stabilizerOrbit X x)) ⟨x, fun _ h => h⟩).val

/-- Naturality along open-subgroup inclusions `U ≤ Stab_G(x)` shows that `α_U(x)` agrees with
`recoverFun α x` for every open subgroup `U` fixing `x`. -/
theorem recoverFun_eq_of_fixed
    (α : (openOrbitFixedPoints G).obj X ⟶ (openOrbitFixedPoints G).obj Y)
    (U : OpenOrbit G) (x : FixedPoints X.obj U.subgroup.toSubgroup) :
    (α.app (op U) x).val = recoverFun α x.val := by
  have hle : U.subgroup ≤ (stabilizerOrbit X x.val).subgroup := fun g hg => x.2 g hg
  let ι : U ⟶ stabilizerOrbit X x.val := OpenOrbit.homOfLE hle
  have hnat := α.naturality_apply ι.op ⟨x.val, fun _ h => h⟩
  have hval := congrArg Subtype.val hnat
  have hlhs : ((openOrbitFixedPoints G).obj X).map ι.op ⟨x.val, fun _ h => h⟩ = x := by
    apply Subtype.ext
    exact fixedPointsMap_orbitHomOfLE_val X.obj hle ⟨x.val, fun _ h => h⟩
  rw [hlhs] at hval
  exact hval.trans (fixedPointsMap_orbitHomOfLE_val Y.obj hle _)

/-- Naturality along the conjugate orbit isomorphism `G / Stab_G(g · x) ≅ G / Stab_G(x)` proves
that `recoverFun α` is `G`-equivariant (even when stabilizers are non-normal and non-included). -/
theorem recoverFun_equivariant
    (α : (openOrbitFixedPoints G).obj X ⟶ (openOrbitFixedPoints G).obj Y)
    (g : G) (x : Carrier X.obj) :
    recoverFun α (CompactOrbitTests.act X.obj g x) =
      CompactOrbitTests.act Y.obj g (recoverFun α x) := by
  let μ := (stabilizerConjIso X g x).hom
  have hnat := α.naturality_apply μ.op ⟨x, fun _ h => h⟩
  have hval := congrArg Subtype.val hnat
  have hlhs :
      ((openOrbitFixedPoints G).obj X).map μ.op ⟨x, fun _ h => h⟩ =
        ⟨CompactOrbitTests.act X.obj g x, fun _ h => h⟩ := by
    apply Subtype.ext
    exact fixedPointsMap_orbitHomOfConj_val X.obj
      (U := (stabilizerOrbit X (CompactOrbitTests.act X.obj g x)).subgroup.toSubgroup)
      (V := (stabilizerOrbit X x).subgroup.toSubgroup)
      g (fun u hu => (stabilizerOrbit_act_iff X g x u).mp hu) ⟨x, fun _ h => h⟩
  rw [hlhs] at hval
  exact hval.trans (fixedPointsMap_orbitHomOfConj_val Y.obj
    (U := (stabilizerOrbit X (CompactOrbitTests.act X.obj g x)).subgroup.toSubgroup)
    (V := (stabilizerOrbit X x).subgroup.toSubgroup)
    g (fun u hu => (stabilizerOrbit_act_iff X g x u).mp hu) _)

/-- The `G`-equivariant morphism `X ⟶ Y` recovered from a natural transformation of open-orbit
fixed-point presheaves. -/
def recoverHom (α : (openOrbitFixedPoints G).obj X ⟶ (openOrbitFixedPoints G).obj Y) : X ⟶ Y :=
  ObjectProperty.homMk (SingleObj.natTrans (↾(recoverFun α)) (fun g => by
    apply ConcreteCategory.hom_ext
    intro x
    exact recoverFun_equivariant α g x))

@[simp]
theorem recoverHom_apply
    (α : (openOrbitFixedPoints G).obj X ⟶ (openOrbitFixedPoints G).obj Y) (x : Carrier X.obj) :
    (recoverHom α).hom.app (SingleObj.star G) x = recoverFun α x :=
  rfl

theorem openOrbitFixedPoints_map_recoverHom
    (α : (openOrbitFixedPoints G).obj X ⟶ (openOrbitFixedPoints G).obj Y) :
    (openOrbitFixedPoints G).map (recoverHom α) = α := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact (recoverFun_eq_of_fixed α U.unop x).symm

theorem recoverHom_openOrbitFixedPoints_map (f : X ⟶ Y) :
    recoverHom ((openOrbitFixedPoints G).map f) = f := by
  apply ObjectProperty.hom_ext
  ext i x
  rfl

/-- The open-orbit fixed-point presheaf functor on continuous discrete `G`-sets is fully faithful:
natural transformations of open-orbit fixed-point presheaves correspond bijectively to arbitrary
`G`-equivariant maps. -/
def fullyFaithful_openOrbitFixedPoints : (openOrbitFixedPoints G).FullyFaithful where
  preimage := recoverHom
  map_preimage := openOrbitFixedPoints_map_recoverHom
  preimage_map := recoverHom_openOrbitFixedPoints_map

/-- The restricted Yoneda functor `X ↦ Hom_G(G/–, X)` on open orbits is fully faithful on all
continuous discrete `G`-sets. -/
noncomputable def fullyFaithful_openOrbitYoneda [ContinuousMul G] :
    (openOrbitYoneda G).FullyFaithful :=
  (fullyFaithful_openOrbitFixedPoints (G := G)).ofIso (openOrbitYonedaIsoFixedPoints G).symm

end FullFaithfulness

section MathlibAndCompactBridge

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The open-orbit fixed-point presheaf functor on Mathlib's category `DiscreteContAction TopCat G`
of continuous discrete `G`-actions. -/
noncomputable def mathlibOpenOrbitFixedPoints :
    DiscreteContAction TopCat.{u} G ⥤ (OpenOrbit G)ᵒᵖ ⥤ Type u :=
  FiniteInvariantStages.fromMathlibAction ⋙ openOrbitFixedPoints G

/-- Full faithfulness of the open-orbit fixed-point presheaf functor on Mathlib's
`DiscreteContAction TopCat G`. -/
noncomputable def fullyFaithful_mathlibOpenOrbitFixedPoints :
    (mathlibOpenOrbitFixedPoints G).FullyFaithful :=
  FiniteInvariantStages.equivMathlibAction.symm.fullyFaithfulFunctor.comp
    (fullyFaithful_openOrbitFixedPoints (G := G))

variable [ContinuousMul G]

/-- The restricted Yoneda functor on open orbits for Mathlib's category
`DiscreteContAction TopCat G`. -/
noncomputable def mathlibOpenOrbitYoneda :
    DiscreteContAction TopCat.{u} G ⥤ (OpenOrbit G)ᵒᵖ ⥤ Type u :=
  FiniteInvariantStages.fromMathlibAction ⋙ openOrbitYoneda G

/-- Natural isomorphism between restricted Yoneda and fixed-point presheaves on
`DiscreteContAction TopCat G`. -/
noncomputable def mathlibOpenOrbitYonedaIsoFixedPoints :
    mathlibOpenOrbitYoneda G ≅ mathlibOpenOrbitFixedPoints G :=
  Functor.isoWhiskerLeft FiniteInvariantStages.fromMathlibAction (openOrbitYonedaIsoFixedPoints G)

/-- Full faithfulness of the open-orbit restricted Yoneda functor on Mathlib's
`DiscreteContAction TopCat G`. -/
noncomputable def fullyFaithful_mathlibOpenOrbitYoneda :
    (mathlibOpenOrbitYoneda G).FullyFaithful :=
  FiniteInvariantStages.equivMathlibAction.symm.fullyFaithfulFunctor.comp
    (fullyFaithful_openOrbitYoneda (G := G))

/-- For a compact group `G`, every open subgroup has finite coset space `G/U`. -/
theorem finite_quotient_of_isOpen [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Finite (G ⧸ U) := by
  let : TopologicalSpace (G ⧸ U) := ⊥
  let : DiscreteTopology (G ⧸ U) := ⟨rfl⟩
  have hcont : Continuous (fun g : G => (QuotientGroup.mk g : G ⧸ U)) := by
    simpa [orbitFunctor_map_mk, mul_one] using
      continuous_orbitFunctor U hU (QuotientGroup.mk 1)
  have hrange : Set.range (fun g : G => (QuotientGroup.mk g : G ⧸ U)) = Set.univ :=
    Set.range_eq_univ.mpr QuotientGroup.mk_surjective
  have hfin : (Set.univ : Set (G ⧸ U)).Finite := by
    rw [← hrange]
    exact (isCompact_range hcont).finite_of_discrete
  have : Finite (Set.univ : Set (G ⧸ U)) := hfin.to_subtype
  exact Finite.of_equiv (Set.univ : Set (G ⧸ U)) (Equiv.Set.univ (G ⧸ U))

/-- When `G` is compact (e.g. profinite), every open orbit is a finite continuous `G`-set. -/
def openOrbitToFiniteAction [CompactSpace G] :
    OpenOrbit G ⥤ (FiniteInvariantStages.isFiniteAction G).FullSubcategory where
  obj U := ⟨openOrbitObj G U, finite_quotient_of_isOpen G U.subgroup.toSubgroup U.subgroup.isOpen⟩
  map f := ObjectProperty.homMk (ObjectProperty.homMk f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- When `G` is compact, the open-orbit restricted Yoneda functor is the restriction of
`FiniteInvariantStages.probes G` along `openOrbitToFiniteAction G`. -/
def openOrbitYonedaIsoRestrictProbes [CompactSpace G] :
    openOrbitYoneda G ≅
      FiniteInvariantStages.probes G ⋙
        (Functor.whiskeringLeft _ _ _).obj (openOrbitToFiniteAction G).op :=
  Iso.refl _

end MathlibAndCompactBridge

end HigherToposTheory.OpenOrbitPresheaf

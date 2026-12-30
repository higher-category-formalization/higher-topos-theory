module

public import HigherToposTheory.Chapter7.OpenOrbitPresheaf

/-!
# Moving conjugate open-orbit witness in `S₃`

We exhibit genuinely non-normal, pairwise non-included, conjugate open subgroups `U₀, U₁, U₂`
of `S₃ = Equiv.Perm (Fin 3)` (equipped with the discrete profinite topology), together with:

1. Conjugate orbit isomorphisms `η₁ : S₃/U₁ ⟶ S₃/U₀` and `η₂ : S₃/U₂ ⟶ S₃/U₁`, and their
   non-trivial composition `η₂ ≫ η₁ : S₃/U₂ ⟶ S₃/U₀` represented by a 3-cycle.
2. Non-trivial moving action of `η₁`, `η₂`, and `η₂ ≫ η₁` on the fixed-point presheaf of the
   natural `S₃`-set `Fin 3`.
3. Full-faithfulness recovery of an equivariant map `Fin 3 ⟶ Fin 3 ⊕ Fin 3` from its open-orbit
   fixed-point presheaf transformation.
4. A negative witness showing that naturality with respect to subgroup inclusions `U ≤ V` alone
   does NOT force `S₃`-equivariance: a function preserving `U`-fixed points for every `U ≤ S₃`
   commutes with every inclusion morphism yet fails naturality on the conjugate orbit morphism `η₁`.
-/

@[expose] public section

open CategoryTheory Opposite
open HigherToposTheory.CompactOrbitTests
open HigherToposTheory.FiniteInvariantStages
open HigherToposTheory.OpenOrbitPresheaf

namespace HigherToposTheory.OpenOrbitPresheaf.Examples

/-- The non-abelian finite (hence profinite) group `S₃ = Equiv.Perm (Fin 3)`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

local instance : TopologicalSpace S3 := ⊥
local instance : DiscreteTopology S3 := ⟨rfl⟩
local instance : ContinuousMul S3 := ⟨continuous_of_discreteTopology⟩

/-- The stabilizer open subgroup of `i : Fin 3` in `S₃` (order 2, non-normal). -/
def stabOpenSubgroup (i : Fin 3) : OpenSubgroup S3 where
  carrier := {σ : S3 | σ i = i}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b i) = i
    rw [hb, ha]
  inv_mem' {a} ha := by
    change a⁻¹ i = i
    exact (Equiv.symm_apply_eq a).mpr ha.symm
  isOpen' := isOpen_discrete _

/-- The three open orbits `S₃ / U₀`, `S₃ / U₁`, `S₃ / U₂` of `S₃`. -/
def U0 : OpenOrbit S3 := ⟨stabOpenSubgroup 0⟩
def U1 : OpenOrbit S3 := ⟨stabOpenSubgroup 1⟩
def U2 : OpenOrbit S3 := ⟨stabOpenSubgroup 2⟩

/-- The transposition `(0 1) ∈ S₃`. -/
def g1 : S3 := Equiv.swap 0 1
/-- The transposition `(1 2) ∈ S₃`. -/
def g2 : S3 := Equiv.swap 1 2
/-- The transposition `(0 2) ∈ S₃`. -/
def g02 : S3 := Equiv.swap 0 2

/-- `U₀` is not a normal subgroup of `S₃`. -/
theorem not_normal_U0 : ¬ U0.subgroup.toSubgroup.Normal := by
  intro hN
  have hmem : g2 ∈ U0.subgroup.toSubgroup := show g2 0 = 0 by decide
  have hconj : g1 * g2 * g1⁻¹ ∈ U0.subgroup.toSubgroup := hN.conj_mem g2 hmem g1
  have hnot : (g1 * g2 * g1⁻¹) 0 ≠ 0 := by decide
  exact hnot hconj

/-- `U₁` is not a normal subgroup of `S₃`. -/
theorem not_normal_U1 : ¬ U1.subgroup.toSubgroup.Normal := by
  intro hN
  have hmem : g02 ∈ U1.subgroup.toSubgroup := show g02 1 = 1 by decide
  have hconj : g1 * g02 * g1⁻¹ ∈ U1.subgroup.toSubgroup := hN.conj_mem g02 hmem g1
  have hnot : (g1 * g02 * g1⁻¹) 1 ≠ 1 := by decide
  exact hnot hconj

/-- `U₀` and `U₁` are genuinely non-included in either direction. -/
theorem not_le_U0_U1 : ¬ (U0.subgroup ≤ U1.subgroup) ∧ ¬ (U1.subgroup ≤ U0.subgroup) := by
  constructor
  · intro h
    have h1 : g2 ∈ U0.subgroup := show g2 0 = 0 by decide
    have h2 : g2 1 ≠ 1 := by decide
    exact h2 (h h1)
  · intro h
    have h1 : g02 ∈ U1.subgroup := show g02 1 = 1 by decide
    have h2 : g02 0 ≠ 0 := by decide
    exact h2 (h h1)

/-- `U₁` and `U₂` are genuinely non-included in either direction. -/
theorem not_le_U1_U2 : ¬ (U1.subgroup ≤ U2.subgroup) ∧ ¬ (U2.subgroup ≤ U1.subgroup) := by
  constructor
  · intro h
    have h1 : g02 ∈ U1.subgroup := show g02 1 = 1 by decide
    have h2 : g02 2 ≠ 2 := by decide
    exact h2 (h h1)
  · intro h
    have h1 : g1 ∈ U2.subgroup := show g1 2 = 2 by decide
    have h2 : g1 1 ≠ 1 := by decide
    exact h2 (h h1)

theorem conj_U1_U0 : ∀ u, u ∈ U1.subgroup ↔ g1⁻¹ * u * g1 ∈ U0.subgroup := by
  intro u
  change u 1 = 1 ↔ (g1⁻¹ * u * g1) 0 = 0
  have hg10 : g1 0 = 1 := by decide
  have hg11 : g1⁻¹ 1 = 0 := by decide
  constructor
  · intro hu
    change g1⁻¹ (u (g1 0)) = 0
    rw [hg10, hu, hg11]
  · intro hu
    change g1⁻¹ (u (g1 0)) = 0 at hu
    rw [hg10] at hu
    have h := congrArg g1 hu
    simpa [hg10] using h

theorem conj_U2_U1 : ∀ u, u ∈ U2.subgroup ↔ g2⁻¹ * u * g2 ∈ U1.subgroup := by
  intro u
  change u 2 = 2 ↔ (g2⁻¹ * u * g2) 1 = 1
  have hg21 : g2 1 = 2 := by decide
  have hg22 : g2⁻¹ 2 = 1 := by decide
  constructor
  · intro hu
    change g2⁻¹ (u (g2 1)) = 1
    rw [hg21, hu, hg22]
  · intro hu
    change g2⁻¹ (u (g2 1)) = 1 at hu
    rw [hg21] at hu
    have h := congrArg g2 hu
    simpa [hg21] using h

/-- Conjugate orbit isomorphism `S₃/U₁ ≅ S₃/U₀` sending `1 · U₁ ↦ (0 1) · U₀`. -/
def iso1 : U1 ≅ U0 := OpenOrbit.isoOfConj U1 U0 g1 conj_U1_U0

/-- Conjugate orbit isomorphism `S₃/U₂ ≅ S₃/U₁` sending `1 · U₂ ↦ (1 2) · U₁`. -/
def iso2 : U2 ≅ U1 := OpenOrbit.isoOfConj U2 U1 g2 conj_U2_U1

/-- The conjugate orbit morphisms `η₁ : S₃/U₁ ⟶ S₃/U₀` and `η₂ : S₃/U₂ ⟶ S₃/U₁`. -/
def eta1 : U1 ⟶ U0 := iso1.hom
def eta2 : U2 ⟶ U1 := iso2.hom

/-- The composition `η₂ ≫ η₁ : S₃/U₂ ⟶ S₃/U₀` is represented by the non-trivial 3-cycle
`g₂ * g₁` (sending `0 ↦ 2 ↦ 1 ↦ 0`), which does not lie in `U₀` and does not commute with `g₁ * g₂`. -/
theorem eta2_comp_eta1_witness :
    (eta2 ≫ eta1).app (SingleObj.star S3) (QuotientGroup.mk 1) = QuotientGroup.mk (g2 * g1) ∧
    (eta2 ≫ eta1).app (SingleObj.star S3) (QuotientGroup.mk 1) ≠ QuotientGroup.mk 1 ∧
    g2 * g1 ≠ g1 * g2 := by
  have hcomp :
      (eta2 ≫ eta1).app (SingleObj.star S3) (QuotientGroup.mk 1) = QuotientGroup.mk (g2 * g1) :=
    orbitHom_comp_mk_one eta2 eta1
      (orbitHomOfConj_mk_one U2.subgroup.toSubgroup U1.subgroup.toSubgroup g2
        (fun u hu => (conj_U2_U1 u).mp hu))
      (orbitHomOfConj_mk_one U1.subgroup.toSubgroup U0.subgroup.toSubgroup g1
        (fun u hu => (conj_U1_U0 u).mp hu))
  refine ⟨hcomp, ?_, by decide⟩
  rw [hcomp]
  intro heq
  have hmem : (g2 * g1)⁻¹ * 1 ∈ U0.subgroup.toSubgroup := QuotientGroup.eq.mp heq
  have hnot : ((g2 * g1)⁻¹ * 1) 0 ≠ 0 := by decide
  exact hnot hmem

/-- The natural permutation action of `S₃` on `Fin 3`. -/
def fin3Action : SingleObj S3 ⥤ Type where
  obj _ := Fin 3
  map σ := ↾(fun i : Fin 3 => (show S3 from σ) i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Fin 3` as a continuous discrete `S₃`-set. -/
def X3 : (discreteContinuous S3).FullSubcategory :=
  ⟨fin3Action, fun _ => by
    let : TopologicalSpace (Carrier fin3Action) := ⊥
    exact continuous_of_discreteTopology⟩

/-- The `U₀`-fixed point `0 ∈ X₃^{U₀}`. -/
def x0 : FixedPoints X3.obj U0.subgroup.toSubgroup := ⟨(0 : Fin 3), fun _ hg => hg⟩
/-- The `U₁`-fixed point `1 ∈ X₃^{U₁}`. -/
def x1 : FixedPoints X3.obj U1.subgroup.toSubgroup := ⟨(1 : Fin 3), fun _ hg => hg⟩

/-- The contravariant fixed-point maps along `η₁`, `η₂`, and `η₂ ≫ η₁` genuinely move
`0 ↦ 1 ↦ 2` across the distinct non-included fixed-point sets `X₃^{U₀}`, `X₃^{U₁}`, `X₃^{U₂}`. -/
theorem fixedPoints_moving_witness :
    (((openOrbitFixedPoints S3).obj X3).map eta1.op x0).val = (1 : Fin 3) ∧
    (((openOrbitFixedPoints S3).obj X3).map eta2.op x1).val = (2 : Fin 3) ∧
    (((openOrbitFixedPoints S3).obj X3).map (eta2 ≫ eta1).op x0).val = (2 : Fin 3) ∧
    (∃ σ ∈ U1.subgroup, CompactOrbitTests.act X3.obj σ (0 : Fin 3) ≠ (0 : Fin 3)) ∧
    (∃ σ ∈ U0.subgroup, CompactOrbitTests.act X3.obj σ (1 : Fin 3) ≠ (1 : Fin 3)) := by
  have h1 : (((openOrbitFixedPoints S3).obj X3).map eta1.op x0).val = (1 : Fin 3) := by
    change (fixedPointsMap X3.obj (orbitHomOfConj _ _ g1 (fun u hu => (conj_U1_U0 u).mp hu)) x0).val =
      (1 : Fin 3)
    rw [fixedPointsMap_orbitHomOfConj_val]
    change g1 0 = 1
    decide
  have h2 : (((openOrbitFixedPoints S3).obj X3).map eta2.op x1).val = (2 : Fin 3) := by
    change (fixedPointsMap X3.obj (orbitHomOfConj _ _ g2 (fun u hu => (conj_U2_U1 u).mp hu)) x1).val =
      (2 : Fin 3)
    rw [fixedPointsMap_orbitHomOfConj_val]
    change g2 1 = 2
    decide
  have h12 : (((openOrbitFixedPoints S3).obj X3).map (eta2 ≫ eta1).op x0).val = (2 : Fin 3) := by
    have hmk : (eta2 ≫ eta1).app (SingleObj.star S3) (QuotientGroup.mk 1) =
        QuotientGroup.mk (g2 * g1) := (eta2_comp_eta1_witness).1
    change (fixedPointsMap X3.obj (eta2 ≫ eta1) x0).val = (2 : Fin 3)
    rw [fixedPointsMap_val_of_mk_one X3.obj (eta2 ≫ eta1) hmk x0]
    change (g2 * g1) 0 = 2
    decide
  refine ⟨h1, h2, h12,
    ⟨g02, show g02 1 = 1 by decide, show g02 0 ≠ 0 by decide⟩,
    ⟨g2, show g2 0 = 0 by decide, show g2 1 ≠ 1 by decide⟩⟩

/-- The disjoint union of two copies of `Fin 3` with the diagonal `S₃`-action. -/
def twoFin3Action : SingleObj S3 ⥤ Type where
  obj _ := Fin 3 ⊕ Fin 3
  map σ := ↾(fun z : Fin 3 ⊕ Fin 3 =>
    match z with
    | Sum.inl i => Sum.inl ((show S3 from σ) i)
    | Sum.inr i => Sum.inr ((show S3 from σ) i))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro z
    cases z <;> rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    cases z <;> rfl

/-- `Fin 3 ⊕ Fin 3` as a continuous discrete `S₃`-set. -/
def Y3 : (discreteContinuous S3).FullSubcategory :=
  ⟨twoFin3Action, fun _ => by
    let : TopologicalSpace (Carrier twoFin3Action) := ⊥
    exact continuous_of_discreteTopology⟩

/-- The two canonical equivariant inclusions `X₃ ⟶ Y₃`. -/
def inlHom : X3 ⟶ Y3 :=
  ObjectProperty.homMk (SingleObj.natTrans (↾Sum.inl) (fun _ => rfl))

def inrHom : X3 ⟶ Y3 :=
  ObjectProperty.homMk (SingleObj.natTrans (↾Sum.inr) (fun _ => rfl))

/-- An explicit natural transformation of open-orbit fixed-point presheaves sending every
`U`-fixed point `i ∈ X₃^U` to `Sum.inr i ∈ Y₃^U`. -/
def alphaInr : (openOrbitFixedPoints S3).obj X3 ⟶ (openOrbitFixedPoints S3).obj Y3 where
  app U := ↾(fun x => ⟨Sum.inr x.val, fun g hg => congrArg Sum.inr (x.2 g hg)⟩)
  naturality {U V} η := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (η.unop.app (SingleObj.star S3) (QuotientGroup.mk 1))
    apply Subtype.ext
    change Sum.inr (fixedPointsMap X3.obj η.unop x).val =
      (fixedPointsMap Y3.obj η.unop ⟨Sum.inr x.val, _⟩).val
    rw [fixedPointsMap_val_of_mk_one X3.obj η.unop hg.symm x,
      fixedPointsMap_val_of_mk_one Y3.obj η.unop hg.symm]
    rfl

/-- Full faithfulness recovers the non-trivial equivariant map `inrHom` from `alphaInr` and
distinguishes it from `inlHom` on both the fixed-point presheaf and restricted Yoneda models. -/
theorem fullFaithfulness_recovery_witness :
    (fullyFaithful_openOrbitFixedPoints (G := S3)).preimage alphaInr = inrHom ∧
    inrHom ≠ inlHom ∧
    (openOrbitYoneda S3).map inrHom ≠ (openOrbitYoneda S3).map inlHom ∧
    ∀ i : Fin 3,
      ((fullyFaithful_openOrbitFixedPoints (G := S3)).preimage alphaInr).hom.app
        (SingleObj.star S3) i = Sum.inr i := by
  have hpre : (fullyFaithful_openOrbitFixedPoints (G := S3)).preimage alphaInr = inrHom := by
    apply ObjectProperty.hom_ext
    ext _ i
    rfl
  have hne : inrHom ≠ inlHom := by
    intro h
    have h0 := congrArg (fun f : X3 ⟶ Y3 => f.hom.app (SingleObj.star S3) (0 : Fin 3)) h
    change (Sum.inr (0 : Fin 3) : Fin 3 ⊕ Fin 3) = Sum.inl 0 at h0
    cases h0
  refine ⟨hpre, hne, fun h => hne ((fullyFaithful_openOrbitYoneda (G := S3)).map_injective h), ?_⟩
  intro i
  rw [hpre]
  rfl

/-- A non-equivariant function `Fin 3 → Fin 3 ⊕ Fin 3` sending `0 ↦ inl 0`, `1 ↦ inr 1`,
`2 ↦ inl 2`. It has identical point stabilizers (`Stab(badFun i) = Stab(i)` for all `i`) and
therefore preserves `U`-fixed points for every `U ≤ S₃` and commutes with every subgroup inclusion
`U ≤ V`, yet fails naturality on the conjugate orbit morphism `η₁ : S₃/U₁ ⟶ S₃/U₀`. -/
def badFun : Fin 3 → Fin 3 ⊕ Fin 3
  | ⟨0, _⟩ => Sum.inl 0
  | ⟨1, _⟩ => Sum.inr 1
  | ⟨2, _⟩ => Sum.inl 2

/-- `badFun` preserves `U`-fixed points for every open subgroup `U` of `S₃`. -/
def badFixedMap (U : OpenOrbit S3) (x : FixedPoints X3.obj U.subgroup.toSubgroup) :
    FixedPoints Y3.obj U.subgroup.toSubgroup :=
  ⟨badFun x.val, fun g hg => by
    have hx : g x.val = x.val := x.2 g hg
    match hval : x.val with
    | ⟨0, _⟩ =>
      rw [hval] at hx
      change Sum.inl (g 0) = Sum.inl 0
      exact congrArg Sum.inl hx
    | ⟨1, _⟩ =>
      rw [hval] at hx
      change Sum.inr (g 1) = Sum.inr 1
      exact congrArg Sum.inr hx
    | ⟨2, _⟩ =>
      rw [hval] at hx
      change Sum.inl (g 2) = Sum.inl 2
      exact congrArg Sum.inl hx⟩

/-- **Why conjugate orbit morphisms are essential:** `badFixedMap` is strictly natural for EVERY
subgroup inclusion `U ≤ V` in `S₃`, yet fails naturality on the conjugate orbit morphism
`η₁ : S₃/U₁ ⟶ S₃/U₀`, and no `S₃`-equivariant map `X₃ ⟶ Y₃` realizes `badFun`. -/
theorem inclusions_insufficient_conjugate_required :
    (∀ (U V : OpenOrbit S3) (h : U.subgroup ≤ V.subgroup)
      (x : FixedPoints X3.obj V.subgroup.toSubgroup),
      fixedPointsMap Y3.obj (OpenOrbit.homOfLE h) (badFixedMap V x) =
        badFixedMap U (fixedPointsMap X3.obj (OpenOrbit.homOfLE h) x)) ∧
    fixedPointsMap Y3.obj eta1 (badFixedMap U0 x0) ≠
      badFixedMap U1 (fixedPointsMap X3.obj eta1 x0) ∧
    ¬ ∃ f : X3 ⟶ Y3, ∀ i : Fin 3, f.hom.app (SingleObj.star S3) i = badFun i := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V h x
    apply Subtype.ext
    change (fixedPointsMap Y3.obj (orbitHomOfLE h) (badFixedMap V x)).val =
      badFun (fixedPointsMap X3.obj (orbitHomOfLE h) x).val
    rw [fixedPointsMap_orbitHomOfLE_val, fixedPointsMap_orbitHomOfLE_val]
    rfl
  · intro heq
    have hval := congrArg Subtype.val heq
    change (fixedPointsMap Y3.obj (orbitHomOfConj _ _ g1 (fun u hu => (conj_U1_U0 u).mp hu))
        (badFixedMap U0 x0)).val =
      badFun (fixedPointsMap X3.obj (orbitHomOfConj _ _ g1 (fun u hu => (conj_U1_U0 u).mp hu))
        x0).val at hval
    rw [fixedPointsMap_orbitHomOfConj_val, fixedPointsMap_orbitHomOfConj_val] at hval
    change (Sum.inl (g1 0) : Fin 3 ⊕ Fin 3) = badFun (g1 0) at hval
    have hnot : (Sum.inl (g1 0) : Fin 3 ⊕ Fin 3) ≠ badFun (g1 0) := by decide
    exact hnot hval
  · rintro ⟨f, hf⟩
    have hnat := f.hom.naturality_apply (X := SingleObj.star S3) (Y := SingleObj.star S3) g1
      (show X3.obj.obj (SingleObj.star S3) from (0 : Fin 3))
    change f.hom.app (SingleObj.star S3) (g1 0) =
      CompactOrbitTests.act Y3.obj g1 (f.hom.app (SingleObj.star S3) (0 : Fin 3)) at hnat
    rw [hf (g1 0), hf (0 : Fin 3)] at hnat
    change badFun (g1 0) = (Sum.inl (g1 0) : Fin 3 ⊕ Fin 3) at hnat
    have hnot : badFun (g1 0) ≠ (Sum.inl (g1 0) : Fin 3 ⊕ Fin 3) := by decide
    exact hnot hnat

end HigherToposTheory.OpenOrbitPresheaf.Examples

module

public import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import all HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim

/-!
# Complete nonabelian band, section, and realizability comparison (HTT Remark 7.2.2.19)

This module extends `HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim` for
[HTT Remark 7.2.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748) (April 9, 2017,
printed p. 730) with the exact algebraic band/section comparison for centerless fiber groups and
the exact `H³(C₂; Z(G)_ψ)` band-realizability obstruction, distinguishing three genuinely distinct
properties of a nonabelian coefficient system defined up to inner automorphisms:

1. **Having an outer band** (`GroupBand Γ G`: a homomorphism `Γ → Out(G)`),
2. **Realizability by a concrete `1`-gerbe** (`∃ ext : GroupExtension Γ G E, ext.band.Equiv ρ`),
   and
3. **Neutrality / splitting** (`ext.HasSection`, equivalently representability `ρ.IsRepresentable`
   when `Z(G) = 1`).

## Attribution

The mathematical constructions, comparison homomorphisms, realizability criterion, central
obstruction, and finite dihedral witnesses (`DihedralGroup 5` and `DihedralGroup 8`) implement the
source-level specifications contributed by `@Yonoha` on Hub `#3921`:
- Centerless comparison `E ≃* Aut(G) ×_{Out(G)} Γ`, converse `HasSection ↔ band.IsRepresentable`
  when `Z(G) = ⊥`, and the `DihedralGroup 5` centerless nonneutral `1`-gerbe with `C₄ → C₂` base
  change:
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3921#issuecomment-8026560310`
- Exact `C₂`-band realizability criterion via the generic bit-product extension, central
  `H³(C₂; Z(G)_ψ)` obstruction with representative invariance, and the nonrealizable
  `DihedralGroup 8` outer band with `C₄ → C₂` base change:
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3921#issuecomment-8043438828`

## Main results

- **Base change and split realization**: `GroupBand.pullback`, `GroupExtension.pullback`,
  `GroupExtension.pullback_band_equiv`, `GroupExtension.semidirect`,
  `GroupExtension.semidirect_hasSection`, `GroupExtension.semidirect_band_equiv`.
- **Canonical comparison and centerless converse**:
  - `GroupBand.AutPullback`: the fiber product `Aut(G) ×_{Out(G)} Γ`.
  - `GroupExtension.comparisonHom`: `e ↦ (ext.conjAut e, ext.proj e)`, surjective
    (`comparisonHom_surjective`) with kernel `ext.incl '' Z(G)` (`mem_ker_comparisonHom_iff`).
  - `GroupExtension.comparisonMulEquivOfCenterEqBot`: when `Subgroup.center G = ⊥`,
    `E ≃* ext.band.AutPullback` preserving `incl` and `proj`.
  - `GroupExtension.hasSection_iff_band_isRepresentable_of_center_eq_bot`: the exact converse to
    `GroupExtension.HasSection.band_isRepresentable` for centerless fiber groups `G`.
- **Centerless nonneutral `1`-gerbe witness (`DihedralGroup 5`)**:
  - `center_dihedralGroup5_eq_bot`: `Subgroup.center (DihedralGroup 5) = ⊥`.
  - `dihedral5AutExtension`: the literal automorphism extension
    `1 → DihedralGroup 5 → MulAut (DihedralGroup 5) → C₂ → 1` (with `incl = MulAut.conj`).
  - `dihedral5AutExtension_not_hasSection` and `dihedral5AutExtension_band_not_isRepresentable`:
    a nonneutral `1`-gerbe whose fiber group has trivial center.
  - `dihedral5AutExtension_pullback_zmod4_hasSection`: base change along `C₄ → C₂` splits.
- **Exact `C₂`-band realizability and central `H³` obstruction**:
  - `c2Band`, `C2BitData`, `C2BitProduct`, `c2BitProductExtension`,
    `exists_fixed_conj_of_groupExtension_c2Band`, and `c2Band_realizable_iff`.
  - `c2BandObstruction`: `φ g * g⁻¹ ∈ Z(G)`, satisfying `c2BandObstruction_cocycle`,
    `c2BandObstruction_mul_center`, `c2BandObstruction_conj_invariant`, and
    `c2Band_realizable_iff_obstruction_coboundary`.
- **Nonrealizable outer band witness (`DihedralGroup 8`)**:
  - `dihedral8Aut`, `dihedral8Band`, `dihedral8Band_obstruction_eq` (`= DihedralGroup.r 4 ≠ 1`).
  - `dihedral8Band_not_realizable`: for every universe `w` and every `GroupExtension` over `C₂`
    with fiber `DihedralGroup 8`, its band is not equivalent to `dihedral8Band`.
  - `dihedral8Band_pullback_zmod4_isRepresentable` and
    `dihedral8Band_pullback_zmod4_exists_split_extension`: pulling the band back along `C₄ → C₂`
    yields a representable band realized by a neutral semidirect-product extension.

## Scope boundary

This module remains part of the concrete Giraud [31] band/extension layer of HTT Remark 7.2.2.19
(Hub `#3921`, `#4152`). The general sheaf-theoretic band/gerbe classification on an arbitrary
`∞`-topos and comparison with Definition 7.2.2.18 / Corollary 7.2.2.27 remain open (row `7.2.2.19`
stays `planned`).
-/

public section

universe u v w u'

namespace HigherToposTheory.LowDegreeNonabelianCohomologyDim

/-! ### Section 1: Base change of bands and extensions, and split semidirect realizations -/

section PullbackAndSemidirect

variable {Γ : Type u} {Γ' : Type u'} {G : Type v} {E : Type w}
  [Group Γ] [Group Γ'] [Group G] [Group E]

/-- Pull back a `GroupBand Γ G` along a group homomorphism `f : Γ' →* Γ`. -/
@[expose] def GroupBand.pullback (ρ : GroupBand Γ G) (f : Γ' →* Γ) : GroupBand Γ' G where
  act γ' := ρ.act (f γ')
  map_one := by
    rw [_root_.map_one]
    exact ρ.map_one
  map_mul γ₁ γ₂ := by
    rw [_root_.map_mul]
    exact ρ.map_mul (f γ₁) (f γ₂)

/-- Pull back preserves equivalence of bands. -/
theorem GroupBand.Equiv.pullback {ρ₁ ρ₂ : GroupBand Γ G} (h : ρ₁.Equiv ρ₂) (f : Γ' →* Γ) :
    (ρ₁.pullback f).Equiv (ρ₂.pullback f) :=
  fun γ' ↦ h (f γ')

/-- Pull back preserves representability of bands. -/
theorem GroupBand.IsRepresentable.pullback {ρ : GroupBand Γ G} (h : ρ.IsRepresentable)
    (f : Γ' →* Γ) : (ρ.pullback f).IsRepresentable := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α.comp f, fun γ' ↦ hα (f γ')⟩

/-- The fiber product subgroup `E ×_Γ Γ'` for pulling back an extension `ext : GroupExtension Γ G E`
along a group homomorphism `f : Γ' →* Γ`. -/
@[expose] def GroupExtension.pullbackSubgroup (ext : GroupExtension Γ G E) (f : Γ' →* Γ) :
    Subgroup (E × Γ') where
  carrier := {p | ext.proj p.1 = f p.2}
  mul_mem' {p q} hp hq := by
    change ext.proj (p.1 * q.1) = f (p.2 * q.2)
    rw [_root_.map_mul, _root_.map_mul, hp, hq]
  one_mem' := by
    change ext.proj 1 = f 1
    rw [_root_.map_one, _root_.map_one]
  inv_mem' {p} hp := by
    change ext.proj p.1⁻¹ = f p.2⁻¹
    rw [_root_.map_inv, _root_.map_inv, hp]

/-- Pull back a concrete `1`-gerbe `ext : GroupExtension Γ G E` along `f : Γ' →* Γ`. -/
@[expose] def GroupExtension.pullback (ext : GroupExtension Γ G E) (f : Γ' →* Γ) :
    GroupExtension Γ' G (ext.pullbackSubgroup f) where
  incl :=
    { toFun := fun g ↦ ⟨(ext.incl g, 1), by
        change ext.proj (ext.incl g) = f 1
        rw [(ext.exact (ext.incl g)).2 ⟨g, rfl⟩, _root_.map_one]⟩
      map_one' := by ext <;> simp
      map_mul' := fun g₁ g₂ ↦ by ext <;> simp }
  proj :=
    { toFun := fun p ↦ p.1.2
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  incl_injective := fun g₁ g₂ h ↦
    ext.incl_injective (congrArg (fun p : ext.pullbackSubgroup f ↦ p.1.1) h)
  proj_surjective := fun γ' ↦ by
    obtain ⟨e, he⟩ := ext.proj_surjective (f γ')
    exact ⟨⟨(e, γ'), he⟩, rfl⟩
  exact := fun ⟨⟨e, γ'⟩, h⟩ ↦ by
    constructor
    · intro hγ'
      change γ' = 1 at hγ'
      subst hγ'
      change ext.proj e = f 1 at h
      rw [_root_.map_one] at h
      obtain ⟨g, hg⟩ := (ext.exact e).1 h
      refine ⟨g, ?_⟩
      ext
      · exact hg
      · rfl
    · rintro ⟨g, hg⟩
      exact (congrArg (fun p : ext.pullbackSubgroup f ↦ p.1.2) hg).symm

/-- Conjugation in the pulled-back extension agrees with conjugation on the first component. -/
theorem GroupExtension.pullback_conjAut (ext : GroupExtension Γ G E) (f : Γ' →* Γ)
    (p : ext.pullbackSubgroup f) :
    (ext.pullback f).conjAut p = ext.conjAut p.1.1 := by
  ext g
  apply ext.incl_injective
  have h := congrArg (fun q : ext.pullbackSubgroup f ↦ q.1.1) ((ext.pullback f).incl_conjAut p g)
  exact h.trans (ext.incl_conjAut p.1.1 g).symm

/-- The canonical band of a pulled-back extension is equivalent to the pulled-back band. -/
theorem GroupExtension.pullback_band_equiv (ext : GroupExtension Γ G E) (f : Γ' →* Γ) :
    (ext.pullback f).band.Equiv (ext.band.pullback f) := by
  let l : Γ' → ext.pullbackSubgroup f :=
    fun γ' ↦ ⟨(Classical.choose (ext.proj_surjective (f γ')), γ'),
      Classical.choose_spec (ext.proj_surjective (f γ'))⟩
  have hl : ∀ γ', (ext.pullback f).proj (l γ') = γ' := fun _ ↦ rfl
  have h1 : ((ext.pullback f).bandOfLift l hl).Equiv (ext.band.pullback f) := by
    intro γ'
    refine ⟨1, ?_⟩
    rw [_root_.map_one, one_mul]
    change ext.conjAut (Classical.choose (ext.proj_surjective (f γ'))) =
      (ext.pullback f).conjAut (l γ')
    exact (ext.pullback_conjAut f (l γ')).symm
  have h2 : (ext.pullback f).band.Equiv ((ext.pullback f).bandOfLift l hl) :=
    (ext.pullback f).bandOfLift_equiv
      (fun γ' ↦ Classical.choose_spec ((ext.pullback f).proj_surjective γ')) hl
  exact (GroupBand.equiv_equivalence Γ' G).trans h2 h1

/-- The split (neutral) semidirect-product extension `1 → G → G ⋊[α] Γ → Γ → 1` associated to an
actual action `α : Γ →* MulAut G`. -/
@[expose] def GroupExtension.semidirect (α : Γ →* MulAut G) :
    GroupExtension Γ G (G ⋊[α] Γ) where
  incl := SemidirectProduct.inl
  proj := SemidirectProduct.rightHom
  incl_injective := SemidirectProduct.inl_injective
  proj_surjective := fun γ ↦ ⟨SemidirectProduct.inr γ, rfl⟩
  exact := fun p ↦ by
    constructor
    · intro hp
      exact ⟨p.left, SemidirectProduct.ext rfl hp.symm⟩
    · rintro ⟨g, rfl⟩
      rfl

/-- Every semidirect-product extension admits a global section (`SemidirectProduct.inr`). -/
theorem GroupExtension.semidirect_hasSection (α : Γ →* MulAut G) :
    (GroupExtension.semidirect α).HasSection :=
  ⟨SemidirectProduct.inr, by ext _; rfl⟩

/-- Conjugation by `inr γ` in `G ⋊[α] Γ` equals `α γ`. -/
theorem GroupExtension.semidirect_conjAut_inr (α : Γ →* MulAut G) (γ : Γ) :
    (GroupExtension.semidirect α).conjAut (SemidirectProduct.inr γ) = α γ := by
  ext g
  apply SemidirectProduct.inl_injective (φ := α)
  change (GroupExtension.semidirect α).incl
      (((GroupExtension.semidirect α).conjAut (SemidirectProduct.inr γ)) g) =
    SemidirectProduct.inl (φ := α) (α γ g)
  rw [(GroupExtension.semidirect α).incl_conjAut]
  change SemidirectProduct.inr (φ := α) γ * SemidirectProduct.inl (φ := α) g *
      (SemidirectProduct.inr (φ := α) γ)⁻¹ =
    SemidirectProduct.inl (φ := α) (α γ g)
  apply SemidirectProduct.ext <;> simp

/-- If `α : Γ →* MulAut G` represents a band `ρ`, then the neutral semidirect-product extension
`G ⋊[α] Γ` realizes `ρ`. -/
theorem GroupExtension.semidirect_band_equiv {ρ : GroupBand Γ G} {α : Γ →* MulAut G}
    (hα : ∀ γ : Γ, ∃ g : G, ρ.act γ = MulAut.conj g * α γ) :
    (GroupExtension.semidirect α).band.Equiv ρ := by
  have h1 : ((GroupExtension.semidirect α).bandOfLift SemidirectProduct.inr (fun _ ↦ rfl)).Equiv ρ :=
    fun γ ↦ by
      obtain ⟨g, hg⟩ := hα γ
      refine ⟨g, ?_⟩
      change ρ.act γ = MulAut.conj g *
        (GroupExtension.semidirect α).conjAut (SemidirectProduct.inr γ)
      rw [GroupExtension.semidirect_conjAut_inr]
      exact hg
  have h2 : (GroupExtension.semidirect α).band.Equiv
      ((GroupExtension.semidirect α).bandOfLift SemidirectProduct.inr (fun _ ↦ rfl)) :=
    (GroupExtension.semidirect α).bandOfLift_equiv
      (fun γ ↦ Classical.choose_spec ((GroupExtension.semidirect α).proj_surjective γ))
      (fun _ ↦ rfl)
  exact (GroupBand.equiv_equivalence Γ G).trans h2 h1

/-- Every representable band is realized by a neutral (split) extension. -/
theorem GroupBand.IsRepresentable.exists_split_extension {ρ : GroupBand Γ G}
    (h : ρ.IsRepresentable) :
    ∃ (E : Type (max u v)) (_ : Group E) (ext : GroupExtension Γ G E),
      ext.HasSection ∧ ext.band.Equiv ρ := by
  obtain ⟨α, hα⟩ := h
  exact ⟨G ⋊[α] Γ, inferInstance, GroupExtension.semidirect α,
    GroupExtension.semidirect_hasSection α, GroupExtension.semidirect_band_equiv hα⟩

end PullbackAndSemidirect

/-! ### Section 2: Canonical comparison `E →* Aut(G) ×_{Out(G)} Γ` and centerless converse -/

section CenterlessComparison

variable {Γ : Type u} {G : Type v} {E : Type w} [Group Γ] [Group G] [Group E]

/-- Conjugating an inner automorphism by an arbitrary automorphism `φ : MulAut G`. -/
theorem mulAut_conj_apply_eq (φ : MulAut G) (g : G) :
    φ * MulAut.conj g * φ⁻¹ = MulAut.conj (φ g) := by
  ext x
  simp [MulAut.conj_apply]

/-- Swapping an automorphism `φ` past an inner automorphism `MulAut.conj g`. -/
theorem mulAut_mul_conj (φ : MulAut G) (g : G) :
    φ * MulAut.conj g = MulAut.conj (φ g) * φ := by
  have h := mulAut_conj_apply_eq φ g
  calc φ * MulAut.conj g = (φ * MulAut.conj g * φ⁻¹) * φ := by group
    _ = MulAut.conj (φ g) * φ := by rw [h]

/-- The fiber product `Aut(G) ×_{Out(G)} Γ` associated to a `GroupBand Γ G`, realized as the
subgroup of `MulAut G × Γ` consisting of pairs `(α, γ)` whose outer class agrees with `ρ.act γ`. -/
@[expose] def GroupBand.AutPullback (ρ : GroupBand Γ G) : Subgroup (MulAut G × Γ) where
  carrier := {p | ∃ g : G, p.1 = MulAut.conj g * ρ.act p.2}
  one_mem' := by
    obtain ⟨g, hg⟩ := ρ.map_one
    refine ⟨g⁻¹, ?_⟩
    change (1 : MulAut G) = MulAut.conj g⁻¹ * ρ.act 1
    rw [hg, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  mul_mem' {p q} hp hq := by
    obtain ⟨g₁, hg₁⟩ := hp
    obtain ⟨g₂, hg₂⟩ := hq
    obtain ⟨k, hk⟩ := ρ.map_mul p.2 q.2
    refine ⟨g₁ * ρ.act p.2 g₂ * k⁻¹, ?_⟩
    change p.1 * q.1 = MulAut.conj (g₁ * ρ.act p.2 g₂ * k⁻¹) * ρ.act (p.2 * q.2)
    rw [hg₁, hg₂, hk, _root_.map_mul, _root_.map_mul, _root_.map_inv]
    calc (MulAut.conj g₁ * ρ.act p.2) * (MulAut.conj g₂ * ρ.act q.2)
        = MulAut.conj g₁ * (ρ.act p.2 * MulAut.conj g₂) * ρ.act q.2 := by group
      _ = MulAut.conj g₁ * (MulAut.conj (ρ.act p.2 g₂) * ρ.act p.2) * ρ.act q.2 := by
            rw [mulAut_mul_conj]
      _ = MulAut.conj g₁ * MulAut.conj (ρ.act p.2 g₂) * (MulAut.conj k)⁻¹ *
            (MulAut.conj k * (ρ.act p.2 * ρ.act q.2)) := by group
  inv_mem' {p} hp := by
    obtain ⟨g, hg⟩ := hp
    obtain ⟨k, hk⟩ := ρ.map_mul p.2⁻¹ p.2
    obtain ⟨h, hh⟩ := ρ.map_one
    rw [inv_mul_cancel, hh] at hk
    refine ⟨(ρ.act p.2)⁻¹ g⁻¹ * (h⁻¹ * k), ?_⟩
    change p.1⁻¹ = MulAut.conj ((ρ.act p.2)⁻¹ g⁻¹ * (h⁻¹ * k)) * ρ.act p.2⁻¹
    have hmul : ρ.act p.2⁻¹ * ρ.act p.2 = MulAut.conj (k⁻¹ * h) := by
      rw [_root_.map_mul, _root_.map_inv]
      calc ρ.act p.2⁻¹ * ρ.act p.2
          = (MulAut.conj k)⁻¹ * (MulAut.conj k * (ρ.act p.2⁻¹ * ρ.act p.2)) := by group
        _ = (MulAut.conj k)⁻¹ * MulAut.conj h := by rw [← hk]
    have hinv : (ρ.act p.2)⁻¹ = MulAut.conj (h⁻¹ * k) * ρ.act p.2⁻¹ := by
      calc (ρ.act p.2)⁻¹ = (MulAut.conj (k⁻¹ * h))⁻¹ * (ρ.act p.2⁻¹ * ρ.act p.2) * (ρ.act p.2)⁻¹ := by
            rw [hmul]; group
        _ = MulAut.conj (k⁻¹ * h)⁻¹ * ρ.act p.2⁻¹ := by rw [← _root_.map_inv]; group
        _ = MulAut.conj (h⁻¹ * k) * ρ.act p.2⁻¹ := by rw [mul_inv_rev, inv_inv]
    calc p.1⁻¹ = (ρ.act p.2)⁻¹ * (MulAut.conj g)⁻¹ := by rw [hg, mul_inv_rev]
      _ = (ρ.act p.2)⁻¹ * MulAut.conj g⁻¹ := by rw [_root_.map_inv]
      _ = MulAut.conj ((ρ.act p.2)⁻¹ g⁻¹) * (ρ.act p.2)⁻¹ := by rw [mulAut_mul_conj]
      _ = MulAut.conj ((ρ.act p.2)⁻¹ g⁻¹) * (MulAut.conj (h⁻¹ * k) * ρ.act p.2⁻¹) := by
            rw [hinv]
      _ = MulAut.conj ((ρ.act p.2)⁻¹ g⁻¹ * (h⁻¹ * k)) * ρ.act p.2⁻¹ := by
            rw [_root_.map_mul MulAut.conj ((ρ.act p.2)⁻¹ g⁻¹) (h⁻¹ * k), mul_assoc]

private theorem GroupExtension.conjAut_proj_mem_autPullback (ext : GroupExtension Γ G E) (e : E) :
    (ext.conjAut e, ext.proj e) ∈ ext.band.AutPullback := by
  let l := Classical.choose (ext.proj_surjective (ext.proj e))
  have hl : ext.proj l = ext.proj e := Classical.choose_spec (ext.proj_surjective (ext.proj e))
  have hdiff : ext.proj (e * l⁻¹) = 1 := by
    rw [_root_.map_mul, _root_.map_inv, hl, mul_inv_cancel]
  obtain ⟨g, hg⟩ := (ext.exact _).1 hdiff
  refine ⟨g, ?_⟩
  have heq : e = ext.incl g * l := by rw [hg]; group
  change ext.conjAut e = MulAut.conj g * ext.conjAut l
  rw [heq, ext.conjAut_mul, ext.conjAut_incl]

/-- The canonical comparison homomorphism `λ : E →* Aut(G) ×_{Out(G)} Γ` sending
`e ↦ (ext.conjAut e, ext.proj e)`. -/
noncomputable def GroupExtension.comparisonHom (ext : GroupExtension Γ G E) :
    E →* ext.band.AutPullback where
  toFun e := ⟨(ext.conjAut e, ext.proj e), ext.conjAut_proj_mem_autPullback e⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext ?_ (_root_.map_one ext.proj)
    change ext.conjAut 1 = 1
    ext g
    apply ext.incl_injective
    rw [ext.incl_conjAut]
    simp
  map_mul' e₁ e₂ := by
    apply Subtype.ext
    exact Prod.ext (ext.conjAut_mul e₁ e₂) (_root_.map_mul ext.proj e₁ e₂)

@[simp]
theorem GroupExtension.comparisonHom_fst (ext : GroupExtension Γ G E) (e : E) :
    (ext.comparisonHom e).1.1 = ext.conjAut e := by
  rfl

@[simp]
theorem GroupExtension.comparisonHom_snd (ext : GroupExtension Γ G E) (e : E) :
    (ext.comparisonHom e).1.2 = ext.proj e := by
  rfl

/-- On the fiber `G`, `comparisonHom` sends `incl g` to `(MulAut.conj g, 1)`. -/
theorem GroupExtension.comparisonHom_incl (ext : GroupExtension Γ G E) (g : G) :
    (ext.comparisonHom (ext.incl g)).1 = (MulAut.conj g, 1) :=
  Prod.ext (ext.conjAut_incl g) ((ext.exact (ext.incl g)).2 ⟨g, rfl⟩)

/-- The canonical comparison homomorphism `E →* Aut(G) ×_{Out(G)} Γ` is always surjective. -/
theorem GroupExtension.comparisonHom_surjective (ext : GroupExtension Γ G E) :
    Function.Surjective ext.comparisonHom := by
  rintro ⟨⟨α, γ⟩, ⟨g, hg⟩⟩
  let e₀ := Classical.choose (ext.proj_surjective γ)
  have he₀ : ext.proj e₀ = γ := Classical.choose_spec (ext.proj_surjective γ)
  refine ⟨ext.incl g * e₀, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [ext.comparisonHom_fst, ext.conjAut_mul, ext.conjAut_incl]
    exact hg.symm
  · rw [ext.comparisonHom_snd, _root_.map_mul, (ext.exact (ext.incl g)).2 ⟨g, rfl⟩, one_mul, he₀]

/-- The kernel of `comparisonHom` is precisely `ext.incl '' Subgroup.center G`, giving the exact
sequence `1 → Z(G) → E → Aut(G) ×_{Out(G)} Γ → 1`. -/
theorem GroupExtension.mem_ker_comparisonHom_iff (ext : GroupExtension Γ G E) (e : E) :
    e ∈ ext.comparisonHom.ker ↔ ∃ g ∈ Subgroup.center G, ext.incl g = e := by
  constructor
  · intro he
    have h1 : (ext.comparisonHom e).1 = (1, 1) := congrArg Subtype.val he
    have hconj : ext.conjAut e = 1 :=
      (ext.comparisonHom_fst e).symm.trans (congrArg Prod.fst h1)
    have hproj : ext.proj e = 1 :=
      (ext.comparisonHom_snd e).symm.trans (congrArg Prod.snd h1)
    obtain ⟨g, rfl⟩ := (ext.exact e).1 hproj
    refine ⟨g, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro x
    have hgx := DFunLike.congr_fun (ext.conjAut_incl g ▸ hconj) x
    change g * x * g⁻¹ = x at hgx
    calc x * g = (g * x * g⁻¹) * g := by rw [hgx]
      _ = g * x := by group
  · rintro ⟨g, hg, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    rw [ext.comparisonHom_incl]
    refine Prod.ext ?_ rfl
    ext x
    change g * x * g⁻¹ = x
    rw [← Subgroup.mem_center_iff.1 hg x]
    group

/-- When `G` is centerless (`Subgroup.center G = ⊥`), `comparisonHom` is injective. -/
theorem GroupExtension.comparisonHom_injective_of_center_eq_bot (ext : GroupExtension Γ G E)
    (hZ : Subgroup.center G = ⊥) : Function.Injective ext.comparisonHom := by
  rw [injective_iff_map_eq_one]
  intro e he
  obtain ⟨g, hg, rfl⟩ := (ext.mem_ker_comparisonHom_iff e).1 he
  rw [hZ, Subgroup.mem_bot] at hg
  rw [hg, _root_.map_one]

/-- When `G` is centerless, `comparisonHom` induces a canonical group isomorphism
`E ≃* Aut(G) ×_{Out(G)} Γ` preserving `incl` and `proj`. -/
noncomputable def GroupExtension.comparisonMulEquivOfCenterEqBot
    (ext : GroupExtension Γ G E) (hZ : Subgroup.center G = ⊥) :
    E ≃* ext.band.AutPullback :=
  MulEquiv.ofBijective ext.comparisonHom
    ⟨ext.comparisonHom_injective_of_center_eq_bot hZ, ext.comparisonHom_surjective⟩

@[simp]
theorem GroupExtension.comparisonMulEquivOfCenterEqBot_apply (ext : GroupExtension Γ G E)
    (hZ : Subgroup.center G = ⊥) (e : E) :
    ext.comparisonMulEquivOfCenterEqBot hZ e = ext.comparisonHom e := by
  rfl

/-- **Centerless band/section equivalence (HTT Remark 7.2.2.19, Giraud band model).** When the
fiber group `G` has trivial center, a concrete `1`-gerbe `ext : GroupExtension Γ G E` admits a
global section if and only if its outer band `ext.band` is representable by an actual action
`Γ →* MulAut G`. This provides the exact converse to `GroupExtension.HasSection.band_isRepresentable`
for centerless `G`. -/
theorem GroupExtension.hasSection_iff_band_isRepresentable_of_center_eq_bot
    (ext : GroupExtension Γ G E) (hZ : Subgroup.center G = ⊥) :
    ext.HasSection ↔ ext.band.IsRepresentable := by
  refine ⟨GroupExtension.HasSection.band_isRepresentable, fun ⟨α, hα⟩ ↦ ?_⟩
  let liftToPullback : Γ →* ext.band.AutPullback :=
    { toFun := fun γ ↦ ⟨(α γ, γ), by
        obtain ⟨g, hg⟩ := hα γ
        refine ⟨g⁻¹, ?_⟩
        rw [hg, ← mul_assoc, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, one_mul]⟩
      map_one' := by
        apply Subtype.ext
        exact Prod.ext (_root_.map_one α) rfl
      map_mul' := fun γ₁ γ₂ ↦ by
        apply Subtype.ext
        exact Prod.ext (_root_.map_mul α γ₁ γ₂) rfl }
  let eIso := ext.comparisonMulEquivOfCenterEqBot hZ
  refine ⟨eIso.symm.toMonoidHom.comp liftToPullback, ?_⟩
  ext γ
  change ext.proj (eIso.symm (liftToPullback γ)) = γ
  have hcomp : ext.comparisonHom (eIso.symm (liftToPullback γ)) = liftToPullback γ :=
    eIso.apply_symm_apply (liftToPullback γ)
  exact (ext.comparisonHom_snd _).symm.trans (congrArg (fun p : ext.band.AutPullback ↦ p.1.2) hcomp)

end CenterlessComparison

/-! ### Section 3: Centerless nonneutral `1`-gerbe witness (`DihedralGroup 5`) -/

section Dihedral5Witness

/-- The dihedral group `D₁₀ = DihedralGroup 5` has trivial center. -/
theorem center_dihedralGroup5_eq_bot : Subgroup.center (DihedralGroup 5) = ⊥ := by
  ext x
  rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
  constructor
  · intro hx
    cases x with
    | r i =>
      have h := hx (DihedralGroup.sr 0)
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub,
        DihedralGroup.sr.injEq] at h
      have hi : i = 0 := by revert h; decide +revert
      rw [hi]; rfl
    | sr i =>
      have h := hx (DihedralGroup.r 1)
      simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h
      exfalso
      revert h
      decide +revert
  · rintro rfl y
    simp

/-- The explicit automorphism `φ_{a, b}` of `DihedralGroup 5` sending `r i ↦ r (a * i)` and
`sr i ↦ sr (a * i + b)`, for `a : (ZMod 5)ˣ` and `b : ZMod 5`. -/
@[expose] def dihedral5Aut (a : (ZMod 5)ˣ) (b : ZMod 5) : MulAut (DihedralGroup 5) where
  toFun
    | .r i => .r (a.val * i)
    | .sr i => .sr (a.val * i + b)
  invFun
    | .r i => .r (a⁻¹.val * i)
    | .sr i => .sr (a⁻¹.val * (i - b))
  left_inv x := by
    cases x with
    | r i =>
      simp only [← mul_assoc]
      change DihedralGroup.r ((a⁻¹ * a).val * i) = DihedralGroup.r i
      simp
    | sr i =>
      simp only [add_sub_cancel_right, ← mul_assoc]
      change DihedralGroup.sr ((a⁻¹ * a).val * i) = DihedralGroup.sr i
      simp
  right_inv x := by
    cases x with
    | r i =>
      simp only [← mul_assoc]
      change DihedralGroup.r ((a * a⁻¹).val * i) = DihedralGroup.r i
      simp
    | sr i =>
      simp only [← mul_assoc]
      change DihedralGroup.sr ((a * a⁻¹).val * (i - b) + b) = DihedralGroup.sr i
      simp
  map_mul' x y := by
    cases x <;> cases y <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring

@[simp]
theorem dihedral5Aut_r (a : (ZMod 5)ˣ) (b i : ZMod 5) :
    dihedral5Aut a b (DihedralGroup.r i) = DihedralGroup.r (a.val * i) :=
  rfl

@[simp]
theorem dihedral5Aut_sr (a : (ZMod 5)ˣ) (b i : ZMod 5) :
    dihedral5Aut a b (DihedralGroup.sr i) = DihedralGroup.sr (a.val * i + b) :=
  rfl

theorem dihedral5Aut_mul (a₁ a₂ : (ZMod 5)ˣ) (b₁ b₂ : ZMod 5) :
    dihedral5Aut a₁ b₁ * dihedral5Aut a₂ b₂ = dihedral5Aut (a₁ * a₂) (b₁ + a₁.val * b₂) := by
  ext x
  cases x with
  | r i =>
    change DihedralGroup.r (a₁.val * (a₂.val * i)) = DihedralGroup.r ((a₁ * a₂).val * i)
    congr 1; simp [mul_assoc]
  | sr i =>
    change DihedralGroup.sr (a₁.val * (a₂.val * i + b₂) + b₁) =
      DihedralGroup.sr ((a₁ * a₂).val * i + (b₁ + a₁.val * b₂))
    congr 1; simp [mul_add, mul_assoc]; ring

theorem dihedral5Aut_conj_r (k : ZMod 5) :
    MulAut.conj (DihedralGroup.r k) = dihedral5Aut 1 (-(2 * k)) := by
  ext x
  cases x with
  | r i =>
    simp [MulAut.conj_apply]
  | sr i =>
    simp only [MulAut.conj_apply, dihedral5Aut_sr, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, Units.val_one, one_mul, DihedralGroup.sr.injEq]
    ring

theorem dihedral5Aut_conj_sr (k : ZMod 5) :
    MulAut.conj (DihedralGroup.sr k) = dihedral5Aut (-1) (2 * k) := by
  ext x
  cases x with
  | r i =>
    simp [MulAut.conj_apply]
  | sr i =>
    simp only [MulAut.conj_apply, dihedral5Aut_sr, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
      DihedralGroup.r_mul_sr, Units.val_neg, Units.val_one, neg_mul, one_mul, DihedralGroup.sr.injEq]
    ring

private def zmod5UnitOfNeZero (a : ZMod 5) : (ZMod 5)ˣ :=
  if a = 1 then ⟨1, 1, by decide, by decide⟩
  else if a = 2 then ⟨2, 3, by decide, by decide⟩
  else if a = 3 then ⟨3, 2, by decide, by decide⟩
  else ⟨4, 4, by decide, by decide⟩

private theorem zmod5UnitOfNeZero_val (a : ZMod 5) (ha : a ≠ 0) :
    (zmod5UnitOfNeZero a).val = a := by
  have h5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide +revert
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · decide
  · decide
  · decide
  · decide

private theorem zmod5Unit_cases (u : (ZMod 5)ˣ) :
    u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 := by
  have hne : u.val ≠ 0 := by
    intro h0
    have hmul : u.val * u⁻¹.val = 1 := u.val_inv
    rw [h0, zero_mul] at hmul
    exact absurd hmul (by decide)
  have h5 : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 := by decide +revert
  rcases h5 with h | h | h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Every automorphism of `DihedralGroup 5` has the form `dihedral5Aut a b` for unique
`a : (ZMod 5)ˣ` and `b : ZMod 5`. -/
theorem dihedral5Aut_exists_unique (ψ : MulAut (DihedralGroup 5)) :
    ∃! p : (ZMod 5)ˣ × ZMod 5, ψ = dihedral5Aut p.1 p.2 := by
  have hr1 : ∃ a : (ZMod 5)ˣ, ψ (DihedralGroup.r 1) = DihedralGroup.r a.val := by
    cases h : ψ (DihedralGroup.r 1) with
    | sr k =>
      have hsq : ψ (DihedralGroup.r 1 * DihedralGroup.r 1) = 1 := by
        rw [_root_.map_mul, h, DihedralGroup.sr_mul_sr, sub_self]; rfl
      have h2 : DihedralGroup.r (1 : ZMod 5) * DihedralGroup.r 1 = 1 :=
        ψ.injective (hsq.trans (_root_.map_one ψ).symm)
      simp only [DihedralGroup.r_mul_r] at h2
      change DihedralGroup.r (1 + 1 : ZMod 5) = DihedralGroup.r 0 at h2
      exact absurd (DihedralGroup.r.inj h2) (by decide)
    | r a =>
      have ha0 : a ≠ 0 := by
        intro ha
        subst ha
        have : DihedralGroup.r (1 : ZMod 5) = 1 := ψ.injective (h.trans (_root_.map_one ψ).symm)
        change DihedralGroup.r (1 : ZMod 5) = DihedralGroup.r 0 at this
        exact absurd (DihedralGroup.r.inj this) (by decide)
      exact ⟨zmod5UnitOfNeZero a, by rw [zmod5UnitOfNeZero_val a ha0]⟩
  obtain ⟨a, ha⟩ := hr1
  have hr_all : ∀ i : ZMod 5, ψ (DihedralGroup.r i) = DihedralGroup.r (a.val * i) := by
    have hnat : ∀ n : ℕ, ψ (DihedralGroup.r (n : ZMod 5)) = DihedralGroup.r (a.val * (n : ZMod 5)) := by
      intro n
      induction n with
      | zero =>
        change ψ 1 = DihedralGroup.r (a.val * 0)
        rw [_root_.map_one, mul_zero]; rfl
      | succ n ih =>
        rw [Nat.cast_succ, ← DihedralGroup.r_mul_r, _root_.map_mul, ih, ha, DihedralGroup.r_mul_r]
        congr 1; ring
    intro i
    simpa [ZMod.natCast_zmod_val] using hnat i.val
  have hsr0 : ∃ b : ZMod 5, ψ (DihedralGroup.sr 0) = DihedralGroup.sr b := by
    cases h : ψ (DihedralGroup.sr 0) with
    | sr b => exact ⟨b, rfl⟩
    | r k =>
      have heq := hr_all (a⁻¹.val * k)
      have hmul : a.val * (a⁻¹.val * k) = k := by
        rw [← mul_assoc]
        change (a * a⁻¹).val * k = k
        simp
      rw [hmul] at heq
      have hinj := ψ.injective (h.trans heq.symm)
      exact absurd hinj (by simp)
  obtain ⟨b, hb⟩ := hsr0
  refine ⟨(a, b), ?_, ?_⟩
  · ext x
    cases x with
    | r i => exact hr_all i
    | sr i =>
      have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
        simp [DihedralGroup.sr_mul_r]
      rw [dihedral5Aut_sr, hsr, _root_.map_mul, hb, hr_all i, DihedralGroup.sr_mul_r]
      congr 1; ring
  · rintro ⟨a', b'⟩ h'
    have h1 := DFunLike.congr_fun h' (DihedralGroup.r 1)
    have h2 := DFunLike.congr_fun h' (DihedralGroup.sr 0)
    rw [ha, dihedral5Aut_r, mul_one] at h1
    rw [hb, dihedral5Aut_sr, mul_zero, zero_add] at h2
    exact Prod.ext (Units.ext (DihedralGroup.r.inj h1).symm) (DihedralGroup.sr.inj h2).symm

/-- The canonical quotient homomorphism `q : MulAut (DihedralGroup 5) →* Multiplicative (ZMod 2)`
sending `φ_{a, b}` to `1` when `a = ±1` (inner) and to the nontrivial element when `a ∈ {2, 3}`. -/
noncomputable def dihedral5AutProj :
    MulAut (DihedralGroup 5) →* Multiplicative (ZMod 2) where
  toFun ψ :=
    let a := (Classical.choose (dihedral5Aut_exists_unique ψ)).1
    if a = 1 ∨ a = -1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by
    have h1 : Classical.choose (dihedral5Aut_exists_unique (1 : MulAut (DihedralGroup 5))) = (1, 0) :=
      ((Classical.choose_spec (dihedral5Aut_exists_unique (1 : MulAut (DihedralGroup 5)))).2 (1, 0)
        (by ext x; cases x <;> simp)).symm
    change (if (Classical.choose (dihedral5Aut_exists_unique (1 : MulAut (DihedralGroup 5)))).1 = 1 ∨
        (Classical.choose (dihedral5Aut_exists_unique (1 : MulAut (DihedralGroup 5)))).1 = -1
        then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = 1
    rw [h1]
    simp
  map_mul' ψ₁ ψ₂ := by
    set p₁ := Classical.choose (dihedral5Aut_exists_unique ψ₁)
    set p₂ := Classical.choose (dihedral5Aut_exists_unique ψ₂)
    have hp₁ : ψ₁ = dihedral5Aut p₁.1 p₁.2 :=
      (Classical.choose_spec (dihedral5Aut_exists_unique ψ₁)).1
    have hp₂ : ψ₂ = dihedral5Aut p₂.1 p₂.2 :=
      (Classical.choose_spec (dihedral5Aut_exists_unique ψ₂)).1
    have hmul : Classical.choose (dihedral5Aut_exists_unique (ψ₁ * ψ₂)) =
        (p₁.1 * p₂.1, p₁.2 + p₁.1.val * p₂.2) :=
      ((Classical.choose_spec (dihedral5Aut_exists_unique (ψ₁ * ψ₂))).2
        (p₁.1 * p₂.1, p₁.2 + p₁.1.val * p₂.2)
        (by rw [hp₁, hp₂, dihedral5Aut_mul])).symm
    change (if (Classical.choose (dihedral5Aut_exists_unique (ψ₁ * ψ₂))).1 = 1 ∨
        (Classical.choose (dihedral5Aut_exists_unique (ψ₁ * ψ₂))).1 = -1
        then 1 else Multiplicative.ofAdd (1 : ZMod 2)) =
      (if p₁.1 = 1 ∨ p₁.1 = -1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) *
      (if p₂.1 = 1 ∨ p₂.1 = -1 then 1 else Multiplicative.ofAdd (1 : ZMod 2))
    rw [hmul]
    have hiff : ∀ u : (ZMod 5)ˣ, (u = 1 ∨ u = -1) ↔ (u.val = 1 ∨ u.val = 4) := fun u ↦ by
      constructor
      · rintro (rfl | rfl) <;> decide
      · rintro (h | h)
        · exact Or.inl (Units.ext h)
        · exact Or.inr (Units.ext (h.trans (by decide)))
    simp only [hiff, Units.val_mul]
    rcases zmod5Unit_cases p₁.1 with h1 | h1 | h1 | h1 <;>
      rcases zmod5Unit_cases p₂.1 with h2 | h2 | h2 | h2 <;>
      simp [h1, h2] <;> decide

theorem dihedral5AutProj_dihedral5Aut (a : (ZMod 5)ˣ) (b : ZMod 5) :
    dihedral5AutProj (dihedral5Aut a b) =
      if a = 1 ∨ a = -1 then 1 else Multiplicative.ofAdd (1 : ZMod 2) := by
  have hp : Classical.choose (dihedral5Aut_exists_unique (dihedral5Aut a b)) = (a, b) :=
    ((Classical.choose_spec (dihedral5Aut_exists_unique (dihedral5Aut a b))).2 (a, b) rfl).symm
  change (if (Classical.choose (dihedral5Aut_exists_unique (dihedral5Aut a b))).1 = 1 ∨
      (Classical.choose (dihedral5Aut_exists_unique (dihedral5Aut a b))).1 = -1
      then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
  rw [hp]

/-- **Concrete centerless `1`-gerbe over `B(ℤ/2)`**: the literal automorphism extension
`1 → D₁₀ → Aut(D₁₀) → C₂ → 1` with `incl = MulAut.conj` and `G = DihedralGroup 5`. -/
noncomputable def dihedral5AutExtension :
    GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 5) (MulAut (DihedralGroup 5)) where
  incl := MulAut.conj
  proj := dihedral5AutProj
  incl_injective := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hmem : g ∈ Subgroup.center (DihedralGroup 5) := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hx := DFunLike.congr_fun hg x
      change g * x * g⁻¹ = x at hx
      calc x * g = (g * x * g⁻¹) * g := by rw [hx]
        _ = g * x := by group
    rw [center_dihedralGroup5_eq_bot, Subgroup.mem_bot] at hmem
    exact hmem
  proj_surjective := by
    intro y
    by_cases hy : Multiplicative.toAdd y = 0
    · refine ⟨1, ?_⟩
      rw [_root_.map_one]
      exact Multiplicative.toAdd.injective (by simp [hy])
    · have hy1 : Multiplicative.toAdd y = 1 := by
        have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact h2 _ hy
      let a2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
      refine ⟨dihedral5Aut a2 0, ?_⟩
      rw [dihedral5AutProj_dihedral5Aut]
      have hne : ¬ (a2 = 1 ∨ a2 = -1) := by
        rintro (h | h)
        · exact absurd (congrArg Units.val h) (by decide)
        · exact absurd (congrArg Units.val h) (by decide)
      simp only [hne, ↓reduceIte]
      exact Multiplicative.toAdd.injective hy1.symm
  exact := fun ψ ↦ by
    obtain ⟨⟨a, b⟩, hψ, -⟩ := dihedral5Aut_exists_unique ψ
    subst hψ
    rw [dihedral5AutProj_dihedral5Aut]
    constructor
    · intro h
      have ha : a = 1 ∨ a = -1 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at h
        exact absurd (congrArg Multiplicative.toAdd h) (by decide)
      rcases ha with rfl | rfl
      · refine ⟨DihedralGroup.r (-(3 * b)), ?_⟩
        rw [dihedral5Aut_conj_r]
        congr 1
        have h5 : -(2 * -(3 * b)) = (6 : ZMod 5) * b := by ring
        rw [h5, show (6 : ZMod 5) = 1 from by decide, one_mul]
      · refine ⟨DihedralGroup.sr (3 * b), ?_⟩
        rw [dihedral5Aut_conj_sr]
        congr 1
        have h5 : 2 * (3 * b) = (6 : ZMod 5) * b := by ring
        rw [h5, show (6 : ZMod 5) = 1 from by decide, one_mul]
    · rintro ⟨g, hg⟩
      cases g with
      | r k =>
        rw [dihedral5Aut_conj_r] at hg
        have hp : (1, -(2 * k)) = (a, b) :=
          (dihedral5Aut_exists_unique (dihedral5Aut a b)).unique hg.symm rfl
        have ha : a = 1 := (congrArg Prod.fst hp).symm
        simp [ha]
      | sr k =>
        rw [dihedral5Aut_conj_sr] at hg
        have hp : (-1, 2 * k) = (a, b) :=
          (dihedral5Aut_exists_unique (dihedral5Aut a b)).unique hg.symm rfl
        have ha : a = -1 := (congrArg Prod.fst hp).symm
        simp [ha]

@[simp]
theorem dihedral5AutExtension_incl : dihedral5AutExtension.incl = MulAut.conj := by
  rfl

@[simp]
theorem dihedral5AutExtension_proj : dihedral5AutExtension.proj = dihedral5AutProj := by
  rfl

/-- The centerless extension `1 → D₁₀ → Aut(D₁₀) → C₂ → 1` does NOT split: no element in the
nontrivial coset (`a ∈ {2, 3} ⊂ (ZMod 5)ˣ`) has order `2`, since `a² = 4 ≠ 1`. -/
theorem dihedral5AutExtension_not_hasSection : ¬ dihedral5AutExtension.HasSection := by
  rintro ⟨s, hs⟩
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨⟨a, b⟩, hsu, -⟩ := dihedral5Aut_exists_unique (s u)
  have hproj : dihedral5AutProj (s u) = u := DFunLike.congr_fun hs u
  rw [hsu, dihedral5AutProj_dihedral5Aut] at hproj
  have hne : ¬ (a = 1 ∨ a = -1) := by
    intro ha
    simp only [ha, ↓reduceIte] at hproj
    exact absurd (congrArg Multiplicative.toAdd hproj) (by decide)
  have hsq : s u * s u = 1 := by
    rw [← _root_.map_mul]
    have hu2 : u * u = 1 := Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) + 1 = 0)
    rw [hu2, _root_.map_one]
  rw [hsu, dihedral5Aut_mul] at hsq
  have ha2val : a.val * a.val = 1 := by
    have h1 := DFunLike.congr_fun hsq (DihedralGroup.r 1)
    rw [dihedral5Aut_r, mul_one, MulAut.one_apply] at h1
    exact DihedralGroup.r.inj h1
  rcases zmod5Unit_cases a with h | h | h | h
  · exact hne (Or.inl (Units.ext h))
  · rw [h] at ha2val; exact absurd ha2val (by decide)
  · rw [h] at ha2val; exact absurd ha2val (by decide)
  · exact hne (Or.inr (Units.ext (h.trans (by decide))))

/-- Equivalently, the outer band of `dihedral5AutExtension` is not representable by an actual
action `C₂ →* Aut(D₁₀)`. -/
theorem dihedral5AutExtension_band_not_isRepresentable :
    ¬ dihedral5AutExtension.band.IsRepresentable :=
  fun h ↦ dihedral5AutExtension_not_hasSection
    ((dihedral5AutExtension.hasSection_iff_band_isRepresentable_of_center_eq_bot
      center_dihedralGroup5_eq_bot).2 h)

/-- The canonical quotient homomorphism `C₄ →* C₂` (multiplicatively on `ZMod 4` and `ZMod 2`). -/
@[expose] def zmod4To2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

/-- **Positive base change for `dihedral5AutExtension`:** pulling back along `C₄ → C₂` yields a
split (neutral) extension, using the order-4 automorphism `φ_{2, 0}` of `DihedralGroup 5`. -/
theorem dihedral5AutExtension_pullback_zmod4_hasSection :
    (dihedral5AutExtension.pullback zmod4To2).HasSection := by
  let a2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let φ : MulAut (DihedralGroup 5) := dihedral5Aut a2 0
  have hφ4 : φ ^ 4 = 1 := by
    have hpow : φ ^ 4 = φ * (φ * (φ * φ)) := by
      simp [pow_succ, mul_assoc]
    have h16 : (2 : ZMod 5) * (2 * (2 * 2)) = 1 := by decide
    rw [hpow]
    ext x
    simp only [φ, dihedral5Aut_mul]
    cases x with
    | r i =>
      simp only [dihedral5Aut_r, MulAut.one_apply, Units.val_mul, a2, h16, one_mul]
    | sr i =>
      simp only [dihedral5Aut_sr, MulAut.one_apply, Units.val_mul, a2, h16, one_mul, mul_zero,
        add_zero]
  let α : Multiplicative (ZMod 4) →* MulAut (DihedralGroup 5) :=
    { toFun := fun γ ↦ φ ^ (Multiplicative.toAdd γ).val
      map_one' := by
        change φ ^ (0 : ZMod 4).val = 1
        simp
      map_mul' := fun γ₁ γ₂ ↦ by
        change φ ^ (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂).val =
          φ ^ (Multiplicative.toAdd γ₁).val * φ ^ (Multiplicative.toAdd γ₂).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd γ₁).val + (Multiplicative.toAdd γ₂).val) 4
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hφ4, one_pow, one_mul] }
  have hproj_φ : dihedral5AutProj φ = Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [dihedral5AutProj_dihedral5Aut]
    have hne : ¬ (a2 = 1 ∨ a2 = -1) := by
      rintro (h | h)
      · exact absurd (congrArg Units.val h) (by decide)
      · exact absurd (congrArg Units.val h) (by decide)
    simp only [hne, ↓reduceIte]
  have hcompat : ∀ γ : Multiplicative (ZMod 4), dihedral5AutProj (α γ) = zmod4To2 γ := by
    intro γ
    change dihedral5AutProj (φ ^ (Multiplicative.toAdd γ).val) = zmod4To2 γ
    rw [_root_.map_pow, hproj_φ]
    apply Multiplicative.toAdd.injective
    have h4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases h4 (Multiplicative.toAdd γ) with h | h | h | h
    · change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd γ).val) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd γ)
      rw [h]; decide
    · change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd γ).val) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd γ)
      rw [h]; decide
    · change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd γ).val) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd γ)
      rw [h]
      have hcast2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0 := by
        rw [show (2 : ZMod 4) = 1 + 1 from rfl, _root_.map_add, _root_.map_one]; decide
      rw [hcast2]; decide
    · change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd γ).val) =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd γ)
      rw [h]
      have hcast3 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1 := by
        rw [show (3 : ZMod 4) = 1 + 1 + 1 from rfl, _root_.map_add, _root_.map_add, _root_.map_one]; decide
      rw [hcast3]; decide
  refine ⟨{
    toFun := fun γ ↦ ⟨(α γ, γ), hcompat γ⟩
    map_one' := by apply Subtype.ext; exact Prod.ext (_root_.map_one α) rfl
    map_mul' := fun γ₁ γ₂ ↦ by apply Subtype.ext; exact Prod.ext (_root_.map_mul α γ₁ γ₂) rfl
  }, by ext _; rfl⟩

end Dihedral5Witness

/-! ### Section 4: Exact `C₂`-band realizability criterion and central `H³` obstruction -/

section C2BandRealizability

variable {G : Type v} [Group G]

/-- The `C₂`-band on `G` determined by `φ : MulAut G` and `g : G` with `φ * φ = MulAut.conj g`,
sending `1 ↦ 1` and the nontrivial element `u ↦ φ`. -/
@[expose] def c2Band (φ : MulAut G) (g : G) (hφ : φ * φ = MulAut.conj g) :
    GroupBand (Multiplicative (ZMod 2)) G where
  act γ := if Multiplicative.toAdd γ = 0 then 1 else φ
  map_one := ⟨1, by simp⟩
  map_mul γ₁ γ₂ := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 (Multiplicative.toAdd γ₁) with h1 | h1 <;>
      rcases h2 (Multiplicative.toAdd γ₂) with h2' | h2'
    · refine ⟨1, ?_⟩
      have h12 : Multiplicative.toAdd (γ₁ * γ₂) = 0 := by
        change Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂ = 0
        rw [h1, h2']; decide
      simp [h1, h2', h12]
    · refine ⟨1, ?_⟩
      have h12 : Multiplicative.toAdd (γ₁ * γ₂) = 1 := by
        change Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂ = 1
        rw [h1, h2']; decide
      simp [h1, h2', h12]
    · refine ⟨1, ?_⟩
      have h12 : Multiplicative.toAdd (γ₁ * γ₂) = 1 := by
        change Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂ = 1
        rw [h1, h2']; decide
      simp [h1, h2', h12]
    · refine ⟨g⁻¹, ?_⟩
      have h12 : Multiplicative.toAdd (γ₁ * γ₂) = 0 := by
        change Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂ = 0
        rw [h1, h2']; decide
      simp only [h1, h2', h12, ↓reduceIte, one_ne_zero, hφ, ← _root_.map_mul, inv_mul_cancel,
        _root_.map_one]

/-- **Necessity of the `C₂`-band realizability criterion.** If ANY group extension
`1 → G → E → C₂ → 1` (in any universe `w`) realizes `c2Band φ g hφ`, then there exists `h : G`
with `φ * φ = MulAut.conj h` and `φ h = h`. -/
theorem exists_fixed_conj_of_groupExtension_c2Band {E : Type w} [Group E]
    {φ : MulAut G} {g : G} {hφ : φ * φ = MulAut.conj g}
    (ext : GroupExtension (Multiplicative (ZMod 2)) G E)
    (heq : ext.band.Equiv (c2Band φ g hφ)) :
    ∃ h : G, φ * φ = MulAut.conj h ∧ φ h = h := by
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let t₀ : E := Classical.choose (ext.proj_surjective u)
  have ht₀ : ext.proj t₀ = u := Classical.choose_spec (ext.proj_surjective u)
  obtain ⟨k, hk⟩ := heq u
  have hact : (c2Band φ g hφ).act u = φ := by
    change (if (1 : ZMod 2) = 0 then 1 else φ) = φ
    simp
  rw [hact] at hk
  let t : E := ext.incl k * t₀
  have ht_proj : ext.proj t = u := by
    change ext.proj (ext.incl k * t₀) = u
    rw [_root_.map_mul, (ext.exact (ext.incl k)).2 ⟨k, rfl⟩, one_mul, ht₀]
  have ht_conj : ext.conjAut t = φ := by
    change ext.conjAut (ext.incl k * t₀) = φ
    rw [ext.conjAut_mul, ext.conjAut_incl]
    exact hk.symm
  have ht2_proj : ext.proj (t * t) = 1 := by
    rw [_root_.map_mul, ht_proj]
    exact Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) + 1 = 0)
  obtain ⟨h, hh⟩ := (ext.exact (t * t)).1 ht2_proj
  refine ⟨h, ?_, ?_⟩
  · rw [← ht_conj, ← ext.conjAut_mul, ← hh, ext.conjAut_incl]
  · apply ext.incl_injective
    rw [← ht_conj, ext.incl_conjAut, hh]
    group

/-- Bundled data `(aut, cocycle)` for constructing a `C₂`-extension of `G` via the bit-product
group law `(x, a) * (y, b) = (x * aut^a(y) * cocycle^(a*b), a + b)`. -/
structure C2BitData (G : Type v) [Group G] where
  /-- Outer-action representative `φ : MulAut G`. -/
  aut : MulAut G
  /-- Fixed element `h : G` witnessing `φ² = conj h`. -/
  cocycle : G
  /-- `φ² = MulAut.conj h`. -/
  aut_sq : aut * aut = MulAut.conj cocycle
  /-- `φ h = h`. -/
  aut_cocycle : aut cocycle = cocycle

/-- The generic bit-product group `E = G × ZMod 2` with multiplication
`(x, a) * (y, b) = (x * d.aut^a(y) * d.cocycle^(a*b), a + b)` associated to `d : C2BitData G`. -/
@[ext]
structure C2BitProduct (d : C2BitData G) where
  /-- Component in the fiber group `G`. -/
  fst : G
  /-- Bit component in `ZMod 2`. -/
  snd : ZMod 2

namespace C2BitProduct

variable {d : C2BitData G}

/-- Action of a bit `a : ZMod 2` via `φ` (`0 ↦ id`, `1 ↦ φ`). -/
@[expose] def bitAct (φ : MulAut G) (a : ZMod 2) : MulAut G :=
  if a = 0 then 1 else φ

/-- Factor `h^(a*b)` for bits `a, b : ZMod 2` (`h` when `a = b = 1`, else `1`). -/
@[expose] def bitCocycle (h : G) (a b : ZMod 2) : G :=
  if a = 1 ∧ b = 1 then h else 1

instance : Group (C2BitProduct d) where
  mul p q := ⟨p.fst * bitAct d.aut p.snd q.fst * bitCocycle d.cocycle p.snd q.snd, p.snd + q.snd⟩
  one := ⟨1, 0⟩
  inv p := if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩
  mul_assoc p q r := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hφ2 : ∀ x : G, d.aut (d.aut x) = d.cocycle * x * d.cocycle⁻¹ := fun x ↦
      DFunLike.congr_fun d.aut_sq x
    apply C2BitProduct.ext
    · change (p.fst * bitAct d.aut p.snd q.fst * bitCocycle d.cocycle p.snd q.snd) *
          bitAct d.aut (p.snd + q.snd) r.fst * bitCocycle d.cocycle (p.snd + q.snd) r.snd =
        p.fst * bitAct d.aut p.snd
          (q.fst * bitAct d.aut q.snd r.fst * bitCocycle d.cocycle q.snd r.snd) *
          bitCocycle d.cocycle p.snd (q.snd + r.snd)
      rcases h2 p.snd with ha | ha <;> rcases h2 q.snd with hb | hb <;>
        rcases h2 r.snd with hc | hc
      · simp [ha, hb, hc, bitAct, bitCocycle, mul_assoc]
      · simp [ha, hb, hc, bitAct, bitCocycle, mul_assoc]
      · simp [ha, hb, hc, bitAct, bitCocycle, mul_assoc]
      · simp [ha, hb, hc, bitAct, bitCocycle, mul_assoc]
      · simp [ha, hb, hc, bitAct, bitCocycle, mul_assoc]
      · simp [ha, hb, hc, bitAct, bitCocycle, mul_assoc]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [ha, hb, hc, h11, bitAct, bitCocycle, one_ne_zero, ↓reduceIte,
          and_self, and_false, add_zero, zero_ne_one, _root_.map_mul, MulAut.one_apply, mul_one,
          hφ2]
        group
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [ha, hb, hc, h11, bitAct, bitCocycle, one_ne_zero, ↓reduceIte,
          and_self, false_and, and_false, zero_ne_one, _root_.map_mul, MulAut.one_apply, mul_one,
          hφ2, d.aut_cocycle]
        group
    · change (p.snd + q.snd) + r.snd = p.snd + (q.snd + r.snd)
      exact add_assoc _ _ _
  one_mul p := by
    apply C2BitProduct.ext
    · change 1 * bitAct d.aut 0 p.fst * bitCocycle d.cocycle 0 p.snd = p.fst
      simp [bitAct, bitCocycle]
    · exact zero_add p.snd
  mul_one p := by
    apply C2BitProduct.ext
    · change p.fst * bitAct d.aut p.snd 1 * bitCocycle d.cocycle p.snd 0 = p.fst
      simp [bitAct, bitCocycle]
    · exact add_zero p.snd
  inv_mul_cancel p := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 p.snd with ha | ha
    · apply C2BitProduct.ext
      · change (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).fst *
            bitAct d.aut (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).snd p.fst *
            bitCocycle d.cocycle (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).snd p.snd = 1
        simp [ha, bitAct, bitCocycle]
      · change (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).snd + p.snd = 0
        simp [ha]
    · apply C2BitProduct.ext
      · change (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).fst *
            bitAct d.aut (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).snd p.fst *
            bitCocycle d.cocycle (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).snd p.snd = 1
        simp only [ha, one_ne_zero, ↓reduceIte, bitAct, bitCocycle, and_self]
        calc d.cocycle⁻¹ * d.aut p.fst⁻¹ * d.aut p.fst * d.cocycle
            = d.cocycle⁻¹ * (d.aut p.fst⁻¹ * d.aut p.fst) * d.cocycle := by group
          _ = d.cocycle⁻¹ * d.aut (p.fst⁻¹ * p.fst) * d.cocycle := by rw [← _root_.map_mul]
          _ = 1 := by simp
      · change (if p.snd = 0 then ⟨p.fst⁻¹, 0⟩ else ⟨d.cocycle⁻¹ * d.aut p.fst⁻¹, 1⟩ : C2BitProduct d).snd + p.snd = 0
        simp only [ha, one_ne_zero, ↓reduceIte]
        decide

end C2BitProduct

/-- The reusable bit-product `GroupExtension` realizing `c2Band d.aut d.cocycle d.aut_sq`. -/
@[expose] def c2BitProductExtension (d : C2BitData G) :
    GroupExtension (Multiplicative (ZMod 2)) G (C2BitProduct d) where
  incl :=
    { toFun := fun g ↦ ⟨g, 0⟩
      map_one' := rfl
      map_mul' := fun g₁ g₂ ↦ by
        apply C2BitProduct.ext
        · change g₁ * g₂ = g₁ * C2BitProduct.bitAct d.aut 0 g₂ *
            C2BitProduct.bitCocycle d.cocycle 0 0
          simp [C2BitProduct.bitAct, C2BitProduct.bitCocycle]
        · exact (add_zero (0 : ZMod 2)).symm }
  proj :=
    { toFun := fun p ↦ Multiplicative.ofAdd p.snd
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  incl_injective := fun _ _ heq ↦ congrArg C2BitProduct.fst heq
  proj_surjective := fun γ ↦ ⟨⟨1, Multiplicative.toAdd γ⟩, rfl⟩
  exact := fun p ↦ by
    constructor
    · intro hp
      have hsnd : p.snd = 0 := congrArg Multiplicative.toAdd hp
      exact ⟨p.fst, C2BitProduct.ext rfl hsnd.symm⟩
    · rintro ⟨g, rfl⟩
      rfl

/-- The bit-product extension realizes `c2Band d.aut g hφg` (for any `g` with
`d.aut * d.aut = MulAut.conj g`). -/
theorem c2BitProductExtension_band_equiv (d : C2BitData G) (g : G)
    (hφg : d.aut * d.aut = MulAut.conj g) :
    (c2BitProductExtension d).band.Equiv (c2Band d.aut g hφg) := by
  let ext := c2BitProductExtension d
  let l : Multiplicative (ZMod 2) → C2BitProduct d :=
    fun γ ↦ ⟨1, Multiplicative.toAdd γ⟩
  have hl : ∀ γ, ext.proj (l γ) = γ := fun _ ↦ rfl
  have h1 : (ext.bandOfLift l hl).Equiv (c2Band d.aut g hφg) := by
    intro γ
    refine ⟨1, ?_⟩
    rw [_root_.map_one, one_mul]
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 (Multiplicative.toAdd γ) with hγ | hγ
    · change (if Multiplicative.toAdd γ = 0 then 1 else d.aut) =
        ext.conjAut ⟨1, Multiplicative.toAdd γ⟩
      simp only [hγ, ↓reduceIte]
      ext x
      apply ext.incl_injective
      rw [ext.incl_conjAut]
      change (⟨x, 0⟩ : C2BitProduct d) = (1 : C2BitProduct d) * ⟨x, 0⟩ * 1⁻¹
      simp
    · change (if Multiplicative.toAdd γ = 0 then 1 else d.aut) =
        ext.conjAut ⟨1, Multiplicative.toAdd γ⟩
      simp only [hγ, one_ne_zero, ↓reduceIte]
      ext x
      apply ext.incl_injective
      rw [ext.incl_conjAut]
      have hmul : (⟨1, 1⟩ : C2BitProduct d) * ⟨x, 0⟩ = ⟨d.aut x, 1⟩ := by
        apply C2BitProduct.ext
        · change 1 * C2BitProduct.bitAct d.aut 1 x * C2BitProduct.bitCocycle d.cocycle 1 0 = d.aut x
          simp [C2BitProduct.bitAct, C2BitProduct.bitCocycle]
        · exact add_zero 1
      have hmul2 : (⟨d.aut x, 0⟩ : C2BitProduct d) * ⟨1, 1⟩ = ⟨d.aut x, 1⟩ := by
        apply C2BitProduct.ext
        · change d.aut x * C2BitProduct.bitAct d.aut 0 1 * C2BitProduct.bitCocycle d.cocycle 0 1 = d.aut x
          simp [C2BitProduct.bitAct, C2BitProduct.bitCocycle]
        · exact zero_add 1
      calc (⟨d.aut x, 0⟩ : C2BitProduct d)
          = (⟨d.aut x, 0⟩ * ⟨1, 1⟩) * (⟨1, 1⟩ : C2BitProduct d)⁻¹ := by group
        _ = (⟨1, 1⟩ * ⟨x, 0⟩) * (⟨1, 1⟩ : C2BitProduct d)⁻¹ := by rw [hmul2, ← hmul]
  have h2 : ext.band.Equiv (ext.bandOfLift l hl) :=
    ext.bandOfLift_equiv (fun γ ↦ Classical.choose_spec (ext.proj_surjective γ)) hl
  exact (GroupBand.equiv_equivalence _ _).trans h2 h1

/-- **Exact `C₂`-band realizability criterion.** The band `c2Band φ g hφ` is realized by a
`GroupExtension` over `C₂` if and only if there exists `h : G` with `φ * φ = MulAut.conj h` and
`φ h = h`. -/
theorem c2Band_realizable_iff (φ : MulAut G) (g : G) (hφ : φ * φ = MulAut.conj g) :
    (∃ (E : Type v) (_ : Group E) (ext : GroupExtension (Multiplicative (ZMod 2)) G E),
      ext.band.Equiv (c2Band φ g hφ)) ↔
      ∃ h : G, φ * φ = MulAut.conj h ∧ φ h = h := by
  constructor
  · rintro ⟨E, _, ext, heq⟩
    exact exists_fixed_conj_of_groupExtension_c2Band ext heq
  · rintro ⟨h, hφh, hfix⟩
    let d : C2BitData G := ⟨φ, h, hφh, hfix⟩
    exact ⟨C2BitProduct d, inferInstance, c2BitProductExtension d,
      c2BitProductExtension_band_equiv d g hφ⟩

/-- The central `H³(C₂; Z(G)_ψ)` realizability obstruction `z = φ(g) * g⁻¹` of `c2Band φ g hφ`. -/
@[expose] def c2BandObstruction (φ : MulAut G) (g : G) : G :=
  φ g * g⁻¹

/-- The obstruction `φ(g) * g⁻¹` lies in the center `Z(G)`. -/
theorem c2BandObstruction_mem_center (φ : MulAut G) (g : G) (hφ : φ * φ = MulAut.conj g) :
    c2BandObstruction φ g ∈ Subgroup.center G := by
  have hconj : MulAut.conj (φ g) = MulAut.conj g := by
    rw [← mulAut_conj_apply_eq, ← hφ]
    group
  rw [Subgroup.mem_center_iff]
  intro x
  have hx := DFunLike.congr_fun hconj (g⁻¹ * x * g)
  simp only [MulAut.conj_apply] at hx
  have hx' : (φ g * g⁻¹) * x * (φ g * g⁻¹)⁻¹ = x := by
    calc (φ g * g⁻¹) * x * (φ g * g⁻¹)⁻¹
        = φ g * (g⁻¹ * x * g) * (φ g)⁻¹ := by group
      _ = g * (g⁻¹ * x * g) * g⁻¹ := hx
      _ = x := by group
  change x * (φ g * g⁻¹) = (φ g * g⁻¹) * x
  calc x * (φ g * g⁻¹) = ((φ g * g⁻¹) * x * (φ g * g⁻¹)⁻¹) * (φ g * g⁻¹) := by rw [hx']
    _ = (φ g * g⁻¹) * x := by group

/-- `c2BandObstruction φ g` is a normalized `3`-cocycle: `φ(z) * z = 1`. -/
theorem c2BandObstruction_cocycle (φ : MulAut G) (g : G) (hφ : φ * φ = MulAut.conj g) :
    φ (c2BandObstruction φ g) * c2BandObstruction φ g = 1 := by
  have hφ2g : φ (φ g) = g := by
    have := DFunLike.congr_fun hφ g
    simpa [MulAut.conj_apply] using this
  change φ (φ g * g⁻¹) * (φ g * g⁻¹) = 1
  rw [_root_.map_mul, _root_.map_inv, hφ2g]
  group

/-- Replacing `g` by `g * c` for a central element `c ∈ Z(G)` multiplies the obstruction by the
coboundary `φ(c) * c⁻¹`. -/
theorem c2BandObstruction_mul_center (φ : MulAut G) (g c : G) (hc : c ∈ Subgroup.center G) :
    c2BandObstruction φ (g * c) = c2BandObstruction φ g * (φ c * c⁻¹) := by
  change φ (g * c) * (g * c)⁻¹ = (φ g * g⁻¹) * (φ c * c⁻¹)
  rw [_root_.map_mul, mul_inv_rev]
  have hcinv : c⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hc
  have hφc : φ c ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro y
    simpa using congrArg φ (Subgroup.mem_center_iff.1 hc (φ⁻¹ y))
  have hprod : φ c * c⁻¹ ∈ Subgroup.center G := Subgroup.mul_mem _ hφc hcinv
  have hcomm : g⁻¹ * (φ c * c⁻¹) = (φ c * c⁻¹) * g⁻¹ :=
    Subgroup.mem_center_iff.1 hprod g⁻¹
  calc φ g * φ c * (c⁻¹ * g⁻¹) = φ g * ((φ c * c⁻¹) * g⁻¹) := by group
    _ = φ g * (g⁻¹ * (φ c * c⁻¹)) := by rw [← hcomm]
    _ = (φ g * g⁻¹) * (φ c * c⁻¹) := by group

/-- Changing the representative `φ` to `MulAut.conj k * φ` and `g` to `k * φ k * g` preserves both
the squaring relation and the exact central obstruction `c2BandObstruction`. -/
theorem c2BandObstruction_conj_invariant (φ : MulAut G) (g k : G) (hφ : φ * φ = MulAut.conj g) :
    (MulAut.conj k * φ) * (MulAut.conj k * φ) = MulAut.conj (k * φ k * g) ∧
      c2BandObstruction (MulAut.conj k * φ) (k * φ k * g) = c2BandObstruction φ g := by
  have hsq : (MulAut.conj k * φ) * (MulAut.conj k * φ) = MulAut.conj (k * φ k * g) := by
    calc (MulAut.conj k * φ) * (MulAut.conj k * φ)
        = MulAut.conj k * (φ * MulAut.conj k) * φ := by group
      _ = MulAut.conj k * (MulAut.conj (φ k) * φ) * φ := by rw [mulAut_mul_conj]
      _ = MulAut.conj k * MulAut.conj (φ k) * (φ * φ) := by group
      _ = MulAut.conj (k * φ k * g) := by rw [hφ, _root_.map_mul, _root_.map_mul]
  refine ⟨hsq, ?_⟩
  have hφ2k : φ (φ k) = g * k * g⁻¹ := DFunLike.congr_fun hφ k
  have hz : φ g * g⁻¹ ∈ Subgroup.center G := c2BandObstruction_mem_center φ g hφ
  have hgk : g * k * g⁻¹ * φ g = g * k * (φ g * g⁻¹) := by
    calc g * k * g⁻¹ * φ g = g * k * (g⁻¹ * (φ g * g⁻¹)) * g := by group
      _ = g * k * ((φ g * g⁻¹) * g⁻¹) * g := by rw [Subgroup.mem_center_iff.1 hz g⁻¹]
      _ = g * k * (φ g * g⁻¹) := by group
  change k * φ (k * φ k * g) * k⁻¹ * (k * φ k * g)⁻¹ = φ g * g⁻¹
  rw [_root_.map_mul, _root_.map_mul, hφ2k]
  calc k * (φ k * (g * k * g⁻¹) * φ g) * k⁻¹ * (k * φ k * g)⁻¹
      = k * (φ k * (g * k * g⁻¹ * φ g)) * k⁻¹ * (k * φ k * g)⁻¹ := by group
    _ = k * (φ k * (g * k * (φ g * g⁻¹))) * k⁻¹ * (k * φ k * g)⁻¹ := by rw [hgk]
    _ = k * φ k * g * (k * (φ g * g⁻¹)) * k⁻¹ * (k * φ k * g)⁻¹ := by group
    _ = k * φ k * g * ((φ g * g⁻¹) * k) * k⁻¹ * (k * φ k * g)⁻¹ := by
          rw [← Subgroup.mem_center_iff.1 hz k]
    _ = (k * φ k * g * (φ g * g⁻¹)) * (k * φ k * g)⁻¹ := by group
    _ = ((φ g * g⁻¹) * (k * φ k * g)) * (k * φ k * g)⁻¹ := by
          rw [Subgroup.mem_center_iff.1 hz (k * φ k * g)]
    _ = φ g * g⁻¹ := by group

/-- The realizability condition `∃ h, φ² = conj h ∧ φ h = h` holds if and only if the central
obstruction `c2BandObstruction φ g` is a coboundary `c * (φ c)⁻¹` for some `c ∈ Z(G)` (i.e., its
class in `H³(C₂; Z(G)_ψ)` vanishes). -/
theorem c2Band_realizable_iff_obstruction_coboundary (φ : MulAut G) (g : G)
    (hφ : φ * φ = MulAut.conj g) :
    (∃ h : G, φ * φ = MulAut.conj h ∧ φ h = h) ↔
      ∃ c ∈ Subgroup.center G, c2BandObstruction φ g = c * (φ c)⁻¹ := by
  constructor
  · rintro ⟨h, hφh, hfix⟩
    let c : G := g⁻¹ * h
    have hc : c ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hconj : MulAut.conj h = MulAut.conj g := hφh.symm.trans hφ
      have hx := DFunLike.congr_fun hconj x
      simp only [MulAut.conj_apply] at hx
      change x * (g⁻¹ * h) = (g⁻¹ * h) * x
      calc x * (g⁻¹ * h) = g⁻¹ * (g * x * g⁻¹) * h := by group
        _ = g⁻¹ * (h * x * h⁻¹) * h := by rw [← hx]
        _ = (g⁻¹ * h) * x := by group
    refine ⟨c, hc, ?_⟩
    have hgc : h = g * c := by simp [c]
    have htriv : c2BandObstruction φ h = 1 := by
      change φ h * h⁻¹ = 1
      rw [hfix, mul_inv_cancel]
    rw [hgc, c2BandObstruction_mul_center φ g c hc] at htriv
    calc c2BandObstruction φ g
        = (c2BandObstruction φ g * (φ c * c⁻¹)) * (c * (φ c)⁻¹) := by group
      _ = 1 * (c * (φ c)⁻¹) := by rw [htriv]
      _ = c * (φ c)⁻¹ := one_mul _
  · rintro ⟨c, hc, hcob⟩
    refine ⟨g * c, ?_, ?_⟩
    · rw [hφ]
      ext x
      simp only [MulAut.conj_apply]
      calc g * x * g⁻¹ = g * ((c * x) * c⁻¹) * g⁻¹ := by
            rw [← Subgroup.mem_center_iff.1 hc x]; group
        _ = g * c * x * (g * c)⁻¹ := by group
    · have htriv : c2BandObstruction φ (g * c) = 1 := by
        rw [c2BandObstruction_mul_center φ g c hc, hcob]
        group
      change φ (g * c) * (g * c)⁻¹ = 1 at htriv
      calc φ (g * c) = (φ (g * c) * (g * c)⁻¹) * (g * c) := by group
        _ = g * c := by rw [htriv, one_mul]

end C2BandRealizability

/-! ### Section 5: Nonrealizable `C₂`-band witness on `DihedralGroup 8` -/

section Dihedral8Witness

/-- The order-4 outer automorphism `φ` of `DihedralGroup 8` sending `r i ↦ r (3 * i)` and
`sr i ↦ sr (3 * i - 1)` in `ZMod 8`. -/
@[expose] def dihedral8Aut : MulAut (DihedralGroup 8) where
  toFun
    | .r i => .r (3 * i)
    | .sr i => .sr (3 * i - 1)
  invFun
    | .r i => .r (3 * i)
    | .sr i => .sr (3 * i + 3)
  left_inv x := by
    cases x with
    | r i =>
      change DihedralGroup.r (3 * (3 * i)) = DihedralGroup.r i
      have h : (3 : ZMod 8) * (3 * i) = (9 : ZMod 8) * i := by ring
      rw [h, show (9 : ZMod 8) = 1 from by decide, one_mul]
    | sr i =>
      change DihedralGroup.sr (3 * (3 * i - 1) + 3) = DihedralGroup.sr i
      have h : (3 : ZMod 8) * (3 * i - 1) + 3 = (9 : ZMod 8) * i := by ring
      rw [h, show (9 : ZMod 8) = 1 from by decide, one_mul]
  right_inv x := by
    cases x with
    | r i =>
      change DihedralGroup.r (3 * (3 * i)) = DihedralGroup.r i
      have h : (3 : ZMod 8) * (3 * i) = (9 : ZMod 8) * i := by ring
      rw [h, show (9 : ZMod 8) = 1 from by decide, one_mul]
    | sr i =>
      change DihedralGroup.sr (3 * (3 * i + 3) - 1) = DihedralGroup.sr i
      have h : (3 : ZMod 8) * (3 * i + 3) - 1 = (9 : ZMod 8) * i + (8 : ZMod 8) := by ring
      rw [h, show (9 : ZMod 8) = 1 from by decide, show (8 : ZMod 8) = 0 from by decide,
        one_mul, add_zero]
  map_mul' x y := by
    cases x <;> cases y <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring

/-- `dihedral8Aut² = MulAut.conj (DihedralGroup.r 2)`. -/
theorem dihedral8Aut_sq :
    dihedral8Aut * dihedral8Aut = MulAut.conj (DihedralGroup.r 2) := by
  ext x
  cases x with
  | r i =>
    change DihedralGroup.r (3 * (3 * i)) =
      DihedralGroup.r 2 * DihedralGroup.r i * (DihedralGroup.r 2)⁻¹
    simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    congr 1
    have h : (3 : ZMod 8) * (3 * i) = (9 : ZMod 8) * i := by ring
    rw [h, show (9 : ZMod 8) = 1 from by decide, one_mul]; ring
  | sr i =>
    change DihedralGroup.sr (3 * (3 * i - 1) - 1) =
      DihedralGroup.r 2 * DihedralGroup.sr i * (DihedralGroup.r 2)⁻¹
    simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    congr 1
    have h : (3 : ZMod 8) * (3 * i - 1) - 1 = (9 : ZMod 8) * i - (4 : ZMod 8) := by ring
    rw [h, show (9 : ZMod 8) = 1 from by decide, one_mul]; ring

/-- `dihedral8Aut⁴ = 1`. -/
theorem dihedral8Aut_pow_four : dihedral8Aut ^ 4 = 1 := by
  have h4 : dihedral8Aut ^ 4 = (dihedral8Aut * dihedral8Aut) * (dihedral8Aut * dihedral8Aut) := by
    simp [pow_succ, mul_assoc]
  rw [h4, dihedral8Aut_sq, ← _root_.map_mul, DihedralGroup.r_mul_r]
  ext x
  cases x with
  | r i =>
    simp only [MulAut.conj_apply, MulAut.one_apply, DihedralGroup.inv_r, DihedralGroup.r_mul_r,
      DihedralGroup.r.injEq]
    ring
  | sr i =>
    simp only [MulAut.conj_apply, MulAut.one_apply, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
    have h8 : i - (2 + 2 : ZMod 8) + -(2 + 2 : ZMod 8) = i - (8 : ZMod 8) := by ring
    rw [h8, show (8 : ZMod 8) = 0 from by decide, sub_zero]

/-- The genuine `C₂`-outer band on `DihedralGroup 8` induced by `dihedral8Aut`. -/
@[expose] def dihedral8Band : GroupBand (Multiplicative (ZMod 2)) (DihedralGroup 8) :=
  c2Band dihedral8Aut (DihedralGroup.r 2) dihedral8Aut_sq

/-- The central realizability obstruction of `dihedral8Band` is the nontrivial central element
`DihedralGroup.r 4 ≠ 1`. -/
theorem dihedral8Band_obstruction_eq :
    c2BandObstruction dihedral8Aut (DihedralGroup.r 2) = DihedralGroup.r 4 := by
  change dihedral8Aut (DihedralGroup.r 2) * (DihedralGroup.r 2)⁻¹ = DihedralGroup.r 4
  decide

/-- **Nonrealizable outer band witness (`DihedralGroup 8`).** Although `dihedral8Band` is a genuine
`GroupBand (Multiplicative (ZMod 2)) (DihedralGroup 8)`, no concrete `1`-gerbe
`ext : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 8) E` in ANY universe `w` realizes
`dihedral8Band`. -/
theorem dihedral8Band_not_realizable {E : Type w} [Group E]
    (ext : GroupExtension (Multiplicative (ZMod 2)) (DihedralGroup 8) E) :
    ¬ ext.band.Equiv dihedral8Band := by
  intro heq
  obtain ⟨h, hconj, hfix⟩ := exists_fixed_conj_of_groupExtension_c2Band ext heq
  cases h with
  | r k =>
    have hsr0 := DFunLike.congr_fun (dihedral8Aut_sq.symm.trans hconj) (DihedralGroup.sr 0)
    simp only [MulAut.conj_apply, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hsr0
    have hfix' : (3 : ZMod 8) * k = k := DihedralGroup.r.inj hfix
    exact (by decide : ∀ k : ZMod 8, (0 : ZMod 8) - 2 + -2 = 0 - k + -k → 3 * k = k → False)
      k hsr0 hfix'
  | sr k =>
    have hr1 := DFunLike.congr_fun (dihedral8Aut_sq.symm.trans hconj) (DihedralGroup.r 1)
    simp only [MulAut.conj_apply, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
      DihedralGroup.r.injEq] at hr1
    exact (by decide : ∀ k : ZMod 8, (2 : ZMod 8) + 1 + -2 = k - (k + 1) → False) k hr1

/-- **Positive base change for `dihedral8Band`:** pulling back along `C₄ → C₂` makes the band
representable by the order-4 action `k ↦ dihedral8Aut^k`. -/
theorem dihedral8Band_pullback_zmod4_isRepresentable :
    (dihedral8Band.pullback zmod4To2).IsRepresentable := by
  let α : Multiplicative (ZMod 4) →* MulAut (DihedralGroup 8) :=
    { toFun := fun γ ↦ dihedral8Aut ^ (Multiplicative.toAdd γ).val
      map_one' := by
        change dihedral8Aut ^ (0 : ZMod 4).val = 1
        simp
      map_mul' := fun γ₁ γ₂ ↦ by
        change dihedral8Aut ^ (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂).val =
          dihedral8Aut ^ (Multiplicative.toAdd γ₁).val *
            dihedral8Aut ^ (Multiplicative.toAdd γ₂).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd γ₁).val + (Multiplicative.toAdd γ₂).val) 4
        conv_rhs => rw [← hdiv, pow_add, pow_mul, dihedral8Aut_pow_four, one_pow, one_mul] }
  refine ⟨α, fun γ ↦ ?_⟩
  have h4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  change ∃ g : DihedralGroup 8,
    (if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd γ) = 0
      then 1 else dihedral8Aut) = MulAut.conj g * dihedral8Aut ^ (Multiplicative.toAdd γ).val
  rcases h4 (Multiplicative.toAdd γ) with h | h | h | h
  · rw [h]
    exact ⟨1, by simp⟩
  · rw [h]
    refine ⟨1, ?_⟩
    have hv : (1 : ZMod 4).val = 1 := by decide
    simp [hv]
  · rw [h]
    have hcast2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0 := by
      rw [show (2 : ZMod 4) = 1 + 1 from rfl, _root_.map_add, _root_.map_one]; decide
    have hv : (2 : ZMod 4).val = 2 := by decide
    simp only [hcast2, ↓reduceIte, hv]
    refine ⟨(DihedralGroup.r 2)⁻¹, ?_⟩
    rw [pow_two, dihedral8Aut_sq, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  · rw [h]
    have hcast3 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1 := by
      rw [show (3 : ZMod 4) = 1 + 1 + 1 from rfl, _root_.map_add, _root_.map_add, _root_.map_one]; decide
    have hv : (3 : ZMod 4).val = 3 := by decide
    simp only [hcast3, one_ne_zero, ↓reduceIte, hv]
    refine ⟨(DihedralGroup.r 2)⁻¹, ?_⟩
    have h3 : dihedral8Aut ^ 3 = (dihedral8Aut * dihedral8Aut) * dihedral8Aut := by
      simp [pow_succ, mul_assoc]
    rw [h3, dihedral8Aut_sq, ← mul_assoc, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, one_mul]

/-- After base change along `C₄ → C₂`, `dihedral8Band` is realized by a neutral (split)
semidirect-product extension. -/
theorem dihedral8Band_pullback_zmod4_exists_split_extension :
    ∃ (E : Type) (_ : Group E)
      (ext : GroupExtension (Multiplicative (ZMod 4)) (DihedralGroup 8) E),
      ext.HasSection ∧ ext.band.Equiv (dihedral8Band.pullback zmod4To2) :=
  dihedral8Band_pullback_zmod4_isRepresentable.exists_split_extension

end Dihedral8Witness

end HigherToposTheory.LowDegreeNonabelianCohomologyDim

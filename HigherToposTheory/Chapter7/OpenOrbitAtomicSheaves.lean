module

public import HigherToposTheory.Chapter7.OpenOrbitPresheaf
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Atomic sheaves on open orbits are continuous discrete `G`-sets

HTT Remark 7.1.6.14 (printed p. 716) uses the ordinary topos of sets with a continuous action of
a profinite group `G`. `OpenOrbitPresheaf` shows that the fixed-point presheaf functor
`X ↦ (U ↦ X^U)` from continuous discrete `G`-sets to presheaves on the category `OpenOrbit G` of
open orbits is fully faithful. This file identifies its essential image, for every group `G` with
a topology in which multiplication is continuous (Mac Lane–Moerdijk, *Sheaves in Geometry and
Logic*, III.9, Theorem 1).

## Main results

- `rightOreCondition`: `OpenOrbit G` satisfies the right Ore condition.
- `atomicTopology`: the atomic Grothendieck topology on `OpenOrbit G`, in which a sieve covers
  if and only if it is nonempty.
- `isSheaf_openOrbitFixedPointsObj`: the fixed-point presheaf of a continuous discrete `G`-set is
  an atomic sheaf.
- `sheafAction`, `sheafActionIso`: an atomic sheaf `P` is the fixed-point presheaf of the
  continuous discrete `G`-set `colim_U P(U)`, on which `g` acts through the orbit isomorphisms
  `G/gUg⁻¹ ≅ G/U`.
- `essImage_openOrbitFixedPoints_iff`: a presheaf on `OpenOrbit G` is the fixed-point presheaf of
  a continuous discrete `G`-set if and only if it is an atomic sheaf.
- `isSheaf_yoneda_obj`: representable presheaves are atomic sheaves, so the atomic topology on
  `OpenOrbit G` is subcanonical.
- `openOrbitSheafEquivalence`: continuous discrete `G`-sets are equivalent to sheaves of sets on
  `OpenOrbit G` for the atomic topology.

The comparison of the associated 1-localic ∞-topos with the ∞-topos of local systems on the
Pro-space `BG`, which is the remaining content of Remark 7.1.6.14, is not treated here.
-/

@[expose] public section

open CategoryTheory Opposite Set
open HigherToposTheory.CompactOrbitTests
open HigherToposTheory.FiniteInvariantStages

universe u

namespace HigherToposTheory.OpenOrbitPresheaf

variable {G : Type u} [Group G] [TopologicalSpace G]

section Category

/-- Every morphism `G/U ⟶ G/V` of open orbits is `hU ↦ hgV` for some `g` with `g⁻¹ U g ≤ V`. -/
theorem OpenOrbit.exists_eq_homOfConj {U V : OpenOrbit G} (f : U ⟶ V) :
    ∃ (g : G) (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup),
      f = OpenOrbit.homOfConj g hg := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f.app (SingleObj.star G) (QuotientGroup.mk 1))
  exact ⟨g, conj_mem_of_orbitHom_mk_one f hg.symm, orbitHom_eq_orbitHomOfConj f hg.symm⟩

/-- Two morphisms `hU ↦ hgV` and `hU ↦ hg'V` of open orbits agree if and only if `gV = g'V`. -/
theorem OpenOrbit.homOfConj_eq_iff {U V : OpenOrbit G} (g g' : G)
    (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup)
    (hg' : ∀ u ∈ U.subgroup, g'⁻¹ * u * g' ∈ V.subgroup) :
    OpenOrbit.homOfConj (U := U) (V := V) g hg = OpenOrbit.homOfConj g' hg' ↔
      g⁻¹ * g' ∈ V.subgroup :=
  orbitHomOfConj_eq_iff_mem g g' hg hg'

/-- The identity of an open orbit is `hU ↦ h1U`. -/
theorem OpenOrbit.homOfConj_one (U : OpenOrbit G) :
    OpenOrbit.homOfConj (U := U) (V := U) 1 (fun u hu => by simpa using hu) = 𝟙 U :=
  orbitHomOfConj_one U.subgroup.toSubgroup

/-- Two composites of morphisms of open orbits agree if and only if the products of their
representing elements define the same coset of the target subgroup. -/
theorem OpenOrbit.homOfConj_comp_eq_iff {T U U' V : OpenOrbit G} (a b c d : G)
    (ha : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈ U.subgroup)
    (hb : ∀ u ∈ U.subgroup, b⁻¹ * u * b ∈ V.subgroup)
    (hc : ∀ t ∈ T.subgroup, c⁻¹ * t * c ∈ U'.subgroup)
    (hd : ∀ u ∈ U'.subgroup, d⁻¹ * u * d ∈ V.subgroup) :
    OpenOrbit.homOfConj a ha ≫ OpenOrbit.homOfConj b hb =
        OpenOrbit.homOfConj c hc ≫ OpenOrbit.homOfConj d hd ↔
      (a * b)⁻¹ * (c * d) ∈ V.subgroup := by
  rw [OpenOrbit.homOfConj_comp, OpenOrbit.homOfConj_comp]
  exact OpenOrbit.homOfConj_eq_iff _ _ _ _

variable [ContinuousMul G]

/-- The open orbit `G/gUg⁻¹` of the conjugate open subgroup `gUg⁻¹ = {x | g⁻¹ x g ∈ U}`. -/
def OpenOrbit.conj (g : G) (U : OpenOrbit G) : OpenOrbit G where
  subgroup :=
    { carrier := {x | g⁻¹ * x * g ∈ U.subgroup}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        have h := mul_mem hx hy
        simpa [mul_assoc] using h
      inv_mem' := fun {x} hx => by
        have h := inv_mem hx
        simpa [mul_assoc] using h
      isOpen' := U.subgroup.isOpen.preimage
        ((continuous_const.mul continuous_id).mul continuous_const) }

@[simp]
theorem OpenOrbit.mem_conj (g : G) (U : OpenOrbit G) (x : G) :
    x ∈ (OpenOrbit.conj g U).subgroup ↔ g⁻¹ * x * g ∈ U.subgroup :=
  Iff.rfl

/-- The intersection of two open orbits' subgroups, as an open orbit. -/
def OpenOrbit.inf (U V : OpenOrbit G) : OpenOrbit G :=
  ⟨U.subgroup ⊓ V.subgroup⟩

omit [ContinuousMul G] in
@[simp]
theorem OpenOrbit.mem_inf (U V : OpenOrbit G) (x : G) :
    x ∈ (OpenOrbit.inf U V).subgroup ↔ x ∈ U.subgroup ∧ x ∈ V.subgroup :=
  Iff.rfl

/-- The category of open orbits of `G` satisfies the right Ore condition: a cospan
`G/U ⟶ G/W ⟵ G/V` given by `a` and `b` is completed by `G/(U ∩ (ab⁻¹)V(ab⁻¹)⁻¹)`. -/
theorem rightOreCondition (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    GrothendieckTopology.RightOreCondition (OpenOrbit G) := by
  intro W U V f g
  obtain ⟨a, ha, rfl⟩ := OpenOrbit.exists_eq_homOfConj f
  obtain ⟨b, hb, rfl⟩ := OpenOrbit.exists_eq_homOfConj g
  refine ⟨OpenOrbit.inf U (OpenOrbit.conj (a * b⁻¹) V),
    OpenOrbit.homOfConj 1 (fun t ht => by simpa using ((OpenOrbit.mem_inf _ _ _).mp ht).1),
    OpenOrbit.homOfConj (a * b⁻¹) (fun t ht => ((OpenOrbit.mem_inf _ _ _).mp ht).2), ?_⟩
  exact (OpenOrbit.homOfConj_comp_eq_iff _ _ _ _ _ _ _ _).mpr (by simp)

/-- The atomic Grothendieck topology on the category of open orbits of `G`: a sieve is covering
if and only if it is nonempty. -/
def atomicTopology (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    GrothendieckTopology (OpenOrbit G) :=
  GrothendieckTopology.atomic (rightOreCondition G)

/-- A sieve on an open orbit is covering for the atomic topology if and only if it is nonempty. -/
theorem mem_atomicTopology_iff {V : OpenOrbit G} (S : Sieve V) :
    S ∈ atomicTopology G V ↔ ∃ (U : OpenOrbit G) (f : U ⟶ V), S f :=
  Iff.rfl

end Category

section FixedPointsAreSheaves

variable [ContinuousMul G]

/-- In a compatible family on a sieve of the fixed-point presheaf of `X`, the members at
`hU₁ ↦ haV` and `hU₂ ↦ hbV` are related by the action of any `c` with `aV = cbV`. -/
theorem familyOfElements_val_eq_act (X : (discreteContinuous G).FullSubcategory)
    {V : OpenOrbit G} {S : Sieve V}
    {fam : Presieve.FamilyOfElements ((openOrbitFixedPoints G).obj X) S.arrows}
    (hfam : fam.Compatible) {U₁ U₂ : OpenOrbit G} (a b c : G)
    (ha : ∀ u ∈ U₁.subgroup, a⁻¹ * u * a ∈ V.subgroup)
    (hb : ∀ u ∈ U₂.subgroup, b⁻¹ * u * b ∈ V.subgroup)
    (h₁ : S (OpenOrbit.homOfConj a ha)) (h₂ : S (OpenOrbit.homOfConj b hb))
    (hc : a⁻¹ * (c * b) ∈ V.subgroup) :
    (fam _ h₁).val = CompactOrbitTests.act X.obj c (fam _ h₂).val := by
  have hone : ∀ t ∈ (OpenOrbit.inf U₁ (OpenOrbit.conj c U₂)).subgroup,
      (1 : G)⁻¹ * t * 1 ∈ U₁.subgroup :=
    fun t ht => by simpa using ((OpenOrbit.mem_inf _ _ _).mp ht).1
  have hconj : ∀ t ∈ (OpenOrbit.inf U₁ (OpenOrbit.conj c U₂)).subgroup,
      c⁻¹ * t * c ∈ U₂.subgroup := fun t ht => ((OpenOrbit.mem_inf _ _ _).mp ht).2
  have hcomm : OpenOrbit.homOfConj 1 hone ≫ OpenOrbit.homOfConj a ha =
      OpenOrbit.homOfConj c hconj ≫ OpenOrbit.homOfConj b hb :=
    (OpenOrbit.homOfConj_comp_eq_iff _ _ _ _ _ _ _ _).mpr (by simpa using hc)
  have h := congrArg Subtype.val (hfam _ _ h₁ h₂ hcomm)
  have e₁ := openOrbitFixedPointsObj_map_val X 1 hone (fam _ h₁)
  have e₂ := openOrbitFixedPointsObj_map_val X c hconj (fam _ h₂)
  exact (act_one X.obj _).symm.trans (e₁.symm.trans (h.trans e₂))

/-- The fixed-point presheaf `U ↦ X^U` of a continuous discrete `G`-set is a sheaf for the atomic
topology on the category of open orbits. -/
theorem isSheaf_openOrbitFixedPointsObj (X : (discreteContinuous G).FullSubcategory) :
    Presieve.IsSheaf (atomicTopology G) ((openOrbitFixedPoints G).obj X) := by
  intro V S hS fam hfam
  obtain ⟨U₀, f₀, hf₀⟩ := hS
  obtain ⟨g, hg, rfl⟩ := OpenOrbit.exists_eq_homOfConj f₀
  have hfix : ∀ v ∈ V.subgroup,
      CompactOrbitTests.act X.obj v (CompactOrbitTests.act X.obj g⁻¹ (fam _ hf₀).val) =
        CompactOrbitTests.act X.obj g⁻¹ (fam _ hf₀).val := by
    intro v hv
    have h := familyOfElements_val_eq_act X hfam g g (g * v * g⁻¹) hg hg hf₀ hf₀
      (by simpa [mul_assoc] using hv)
    rw [← CompactOrbitTests.act_mul]
    conv_rhs => rw [h, ← CompactOrbitTests.act_mul]
    congr 1
    group
  refine ⟨⟨CompactOrbitTests.act X.obj g⁻¹ (fam _ hf₀).val, hfix⟩, ?_, ?_⟩
  · intro U f hf
    obtain ⟨h, hh, rfl⟩ := OpenOrbit.exists_eq_homOfConj f
    apply Subtype.ext
    refine (openOrbitFixedPointsObj_map_val X h hh _).trans ?_
    refine (CompactOrbitTests.act_mul X.obj h g⁻¹ _).symm.trans ?_
    exact (familyOfElements_val_eq_act X hfam h g (h * g⁻¹) hh hg hf hf₀ (by simp)).symm
  · intro t ht
    apply Subtype.ext
    have h : CompactOrbitTests.act X.obj g t.val = (fam _ hf₀).val :=
      (openOrbitFixedPointsObj_map_val X g hg t).symm.trans (congrArg Subtype.val (ht _ hf₀))
    change t.val = CompactOrbitTests.act X.obj g⁻¹ (fam _ hf₀).val
    rw [← h, ← CompactOrbitTests.act_mul, inv_mul_cancel, act_one]

end FixedPointsAreSheaves

section Transport

variable (P : (OpenOrbit G)ᵒᵖ ⥤ Type u)

/-- The map `P(G/V) → P(G/U)` induced by the orbit morphism `hU ↦ hgV`. -/
def transport {U V : OpenOrbit G} (g : G) (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup)
    (x : P.obj (op V)) : P.obj (op U) :=
  P.map (OpenOrbit.homOfConj g hg).op x

variable {P}

theorem transport_congr {U V : OpenOrbit G} (g g' : G)
    (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup)
    (hg' : ∀ u ∈ U.subgroup, g'⁻¹ * u * g' ∈ V.subgroup)
    (h : g⁻¹ * g' ∈ V.subgroup) (x : P.obj (op V)) :
    transport P g hg x = transport P g' hg' x := by
  unfold transport
  rw [(OpenOrbit.homOfConj_eq_iff g g' hg hg').mpr h]

theorem transport_transport {T U V : OpenOrbit G} (a b : G)
    (ha : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈ U.subgroup)
    (hb : ∀ u ∈ U.subgroup, b⁻¹ * u * b ∈ V.subgroup) (x : P.obj (op V)) :
    transport P a ha (transport P b hb x) =
      transport P (a * b) (fun t ht => by
        have hv : b⁻¹ * (a⁻¹ * t * a) * b ∈ V.subgroup := hb _ (ha t ht)
        simpa [mul_inv_rev, mul_assoc] using hv) x := by
  unfold transport
  rw [← OpenOrbit.homOfConj_comp a b ha hb, op_comp, P.map_comp]
  rfl

/-- Two composite transports agree as soon as their representing products define the same coset
of the target subgroup. -/
theorem transport_transport_eq {T U U' V : OpenOrbit G} (a b c d : G)
    (ha : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈ U.subgroup)
    (hb : ∀ u ∈ U.subgroup, b⁻¹ * u * b ∈ V.subgroup)
    (hc : ∀ t ∈ T.subgroup, c⁻¹ * t * c ∈ U'.subgroup)
    (hd : ∀ u ∈ U'.subgroup, d⁻¹ * u * d ∈ V.subgroup)
    (h : (a * b)⁻¹ * (c * d) ∈ V.subgroup) (x : P.obj (op V)) :
    transport P a ha (transport P b hb x) = transport P c hc (transport P d hd x) := by
  rw [transport_transport, transport_transport]
  exact transport_congr _ _ _ _ h x

/-- A composite transport is the transport along any representative of the product coset. -/
theorem transport_transport_congr {T U V : OpenOrbit G} (a b c : G)
    (ha : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈ U.subgroup)
    (hb : ∀ u ∈ U.subgroup, b⁻¹ * u * b ∈ V.subgroup)
    (hc : ∀ t ∈ T.subgroup, c⁻¹ * t * c ∈ V.subgroup)
    (h : (a * b)⁻¹ * c ∈ V.subgroup) (x : P.obj (op V)) :
    transport P a ha (transport P b hb x) = transport P c hc x := by
  rw [transport_transport]
  exact transport_congr _ _ _ _ h x

theorem transport_one_self {U : OpenOrbit G}
    (h : ∀ u ∈ U.subgroup, (1 : G)⁻¹ * u * 1 ∈ U.subgroup) (x : P.obj (op U)) :
    transport P 1 h x = x := by
  unfold transport
  rw [OpenOrbit.homOfConj_one U]
  simp

end Transport

section SheafToAction

variable [ContinuousMul G] {P : (OpenOrbit G)ᵒᵖ ⥤ Type u}

/-- The restriction maps of an atomic sheaf are injective. -/
theorem transport_injective (hP : Presieve.IsSheaf (atomicTopology G) P) {U V : OpenOrbit G}
    (g : G) (hg : ∀ u ∈ U.subgroup, g⁻¹ * u * g ∈ V.subgroup) :
    Function.Injective (transport P g hg) := by
  have hcov : Sieve.generate (Presieve.singleton (OpenOrbit.homOfConj g hg)) ∈
      atomicTopology G V :=
    ⟨U, _, Sieve.le_generate _ _ _ (Presieve.singleton_self _)⟩
  have hsh : Presieve.IsSheafFor P (Presieve.singleton (OpenOrbit.homOfConj g hg)) :=
    (Presieve.isSheafFor_iff_generate _).2 (hP _ hcov)
  exact Presieve.isSeparatedFor_singleton.mp hsh.isSeparatedFor

/-- Descent for an atomic sheaf along the projection `G/W ⟶ G/V` of open subgroups `W ≤ V`: a
section over `G/W` that is invariant under all `v ∈ V` comes from a section over `G/V`. -/
theorem exists_transport_one_eq (hP : Presieve.IsSheaf (atomicTopology G) P) {W V : OpenOrbit G}
    (hWV : ∀ w ∈ W.subgroup, (1 : G)⁻¹ * w * 1 ∈ V.subgroup) (y : P.obj (op W))
    (hy : ∀ (T : OpenOrbit G) (a b : G)
      (ha : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈ W.subgroup)
      (hb : ∀ t ∈ T.subgroup, b⁻¹ * t * b ∈ W.subgroup),
      a⁻¹ * b ∈ V.subgroup → transport P a ha y = transport P b hb y) :
    ∃ x : P.obj (op V), transport P 1 hWV x = y := by
  have hcov : Sieve.generate (Presieve.singleton (OpenOrbit.homOfConj 1 hWV)) ∈
      atomicTopology G V :=
    ⟨W, _, Sieve.le_generate _ _ _ (Presieve.singleton_self _)⟩
  have hsh : Presieve.IsSheafFor P (Presieve.singleton (OpenOrbit.homOfConj 1 hWV)) :=
    (Presieve.isSheafFor_iff_generate _).2 (hP _ hcov)
  obtain ⟨x, hx, -⟩ := Presieve.isSheafFor_singleton.mp hsh y (by
    intro T p₁ p₂ hp
    obtain ⟨a, ha, rfl⟩ := OpenOrbit.exists_eq_homOfConj p₁
    obtain ⟨b, hb, rfl⟩ := OpenOrbit.exists_eq_homOfConj p₂
    rw [OpenOrbit.homOfConj_comp_eq_iff] at hp
    exact hy T a b ha hb (by simpa using hp))
  exact ⟨x, hx⟩

variable (P) in
/-- Two sections of `P` over open orbits are identified when they agree on a smaller open
subgroup. The quotient is the colimit of `P(G/U)` over all open subgroups `U`. -/
def germSetoid : Setoid (Σ U : OpenOrbit G, P.obj (op U)) where
  r p q := ∃ (W : OpenOrbit G) (h₁ : ∀ w ∈ W.subgroup, (1 : G)⁻¹ * w * 1 ∈ p.1.subgroup)
    (h₂ : ∀ w ∈ W.subgroup, (1 : G)⁻¹ * w * 1 ∈ q.1.subgroup),
    transport P 1 h₁ p.2 = transport P 1 h₂ q.2
  iseqv :=
    { refl := fun p => ⟨p.1, fun w hw => by simpa using hw, fun w hw => by simpa using hw, rfl⟩
      symm := fun ⟨W, h₁, h₂, h⟩ => ⟨W, h₂, h₁, h.symm⟩
      trans := by
        rintro p q r ⟨W, h₁, h₂, h⟩ ⟨W', h₁', h₂', h'⟩
        have k : ∀ w ∈ (OpenOrbit.inf W W').subgroup, (1 : G)⁻¹ * w * 1 ∈ W.subgroup :=
          fun w hw => by simpa using hw.1
        have k' : ∀ w ∈ (OpenOrbit.inf W W').subgroup, (1 : G)⁻¹ * w * 1 ∈ W'.subgroup :=
          fun w hw => by simpa using hw.2
        refine ⟨OpenOrbit.inf W W', fun w hw => by simpa using h₁ w hw.1,
          fun w hw => by simpa using h₂' w hw.2, ?_⟩
        calc transport P 1 _ p.2
            = transport P 1 k (transport P 1 h₁ p.2) := by
              exact (transport_transport_congr _ _ _ _ _ _ (by simp) _).symm
          _ = transport P 1 k (transport P 1 h₂ q.2) := by rw [h]
          _ = transport P 1 k' (transport P 1 h₁' q.2) :=
              transport_transport_eq _ _ _ _ _ _ _ _ (by simp) _
          _ = transport P 1 k' (transport P 1 h₂' r.2) := by rw [h']
          _ = transport P 1 _ r.2 := transport_transport_congr _ _ _ _ _ _ (by simp) _ }

/-- For an atomic sheaf, identified sections agree on every common smaller open subgroup. -/
theorem transport_eq_of_germSetoid (hP : Presieve.IsSheaf (atomicTopology G) P)
    {p q : Σ U : OpenOrbit G, P.obj (op U)} (h : germSetoid P p q) (W : OpenOrbit G)
    (h₁ : ∀ w ∈ W.subgroup, (1 : G)⁻¹ * w * 1 ∈ p.1.subgroup)
    (h₂ : ∀ w ∈ W.subgroup, (1 : G)⁻¹ * w * 1 ∈ q.1.subgroup) :
    transport P 1 h₁ p.2 = transport P 1 h₂ q.2 := by
  obtain ⟨W', h₁', h₂', h'⟩ := h
  have k : ∀ w ∈ (OpenOrbit.inf W W').subgroup, (1 : G)⁻¹ * w * 1 ∈ W.subgroup :=
    fun w hw => by simpa using hw.1
  have k' : ∀ w ∈ (OpenOrbit.inf W W').subgroup, (1 : G)⁻¹ * w * 1 ∈ W'.subgroup :=
    fun w hw => by simpa using hw.2
  apply transport_injective hP 1 k
  calc transport P 1 k (transport P 1 h₁ p.2)
      = transport P 1 k' (transport P 1 h₁' p.2) :=
        transport_transport_eq _ _ _ _ _ _ _ _ (by simp) _
    _ = transport P 1 k' (transport P 1 h₂' q.2) := by rw [h']
    _ = transport P 1 k (transport P 1 h₂ q.2) :=
        transport_transport_eq _ _ _ _ _ _ _ _ (by simp) _

/-- The action of `g` on sections: `x ∈ P(G/U)` goes to its transport in `P(G/gUg⁻¹)` along the
orbit isomorphism `h(gUg⁻¹) ↦ hgU`. -/
def germAct (P : (OpenOrbit G)ᵒᵖ ⥤ Type u) (g : G) (p : Σ U : OpenOrbit G, P.obj (op U)) :
    Σ U : OpenOrbit G, P.obj (op U) :=
  ⟨OpenOrbit.conj g p.1, transport P g (fun _ hu => hu) p.2⟩

theorem germAct_congr (g : G) {p q : Σ U : OpenOrbit G, P.obj (op U)}
    (h : germSetoid P p q) : germSetoid P (germAct P g p) (germAct P g q) := by
  obtain ⟨W, h₁, h₂, h⟩ := h
  have k : ∀ w ∈ (OpenOrbit.conj g W).subgroup, g⁻¹ * w * g ∈ W.subgroup := fun _ hw => hw
  refine ⟨OpenOrbit.conj g W, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have := h₁ _ hw
    simpa [germAct] using this
  · have := h₂ _ hw
    simpa [germAct] using this
  · calc transport P 1 _ (germAct P g p).2
        = transport P g k (transport P 1 h₁ p.2) :=
          transport_transport_eq _ _ _ _ _ _ _ _ (by simp) _
      _ = transport P g k (transport P 1 h₂ q.2) := by rw [h]
      _ = transport P 1 _ (germAct P g q).2 :=
          transport_transport_eq _ _ _ _ _ _ _ _ (by simp) _

theorem germAct_one (p : Σ U : OpenOrbit G, P.obj (op U)) :
    germSetoid P (germAct P 1 p) p := by
  refine ⟨p.1, fun w hw => ?_, fun w hw => by simpa using hw, ?_⟩
  · simpa [germAct] using hw
  · exact transport_transport_congr _ _ _ _ _ _ (by simp) _

theorem germAct_mul (g h : G) (p : Σ U : OpenOrbit G, P.obj (op U)) :
    germSetoid P (germAct P (g * h) p) (germAct P g (germAct P h p)) := by
  refine ⟨OpenOrbit.conj (g * h) p.1, fun w hw => by simpa [germAct] using hw,
    fun w hw => ?_, ?_⟩
  · have : (g * h)⁻¹ * w * (g * h) ∈ p.1.subgroup := hw
    simpa [germAct, mul_assoc] using this
  · have k : ∀ w ∈ (OpenOrbit.conj (g * h) p.1).subgroup,
        g⁻¹ * w * g ∈ (OpenOrbit.conj h p.1).subgroup := fun w hw => by
      have : (g * h)⁻¹ * w * (g * h) ∈ p.1.subgroup := hw
      simpa [mul_assoc] using this
    calc transport P 1 _ (germAct P (g * h) p).2
        = transport P (g * h) (fun _ hw => hw) p.2 :=
          transport_transport_congr _ _ _ _ _ _ (by simp) _
      _ = transport P g k (transport P h (fun _ hw => hw) p.2) :=
          (transport_transport_congr _ _ _ _ _ _ (by simp) _).symm
      _ = transport P 1 _ (germAct P g (germAct P h p)).2 :=
          (transport_transport_congr _ _ _ _ _ _ (by simp) _).symm

/-- A section over `G/U` is fixed by `U` in the colimit. -/
theorem germAct_of_mem (p : Σ U : OpenOrbit G, P.obj (op U)) {u : G} (hu : u ∈ p.1.subgroup) :
    germSetoid P (germAct P u p) p := by
  refine ⟨p.1, fun w hw => ?_, fun w hw => by simpa using hw, ?_⟩
  · have : u⁻¹ * w * u ∈ p.1.subgroup := mul_mem (mul_mem (inv_mem hu) hw) hu
    simpa [germAct] using this
  · exact transport_transport_congr _ _ _ _ _ _ (by simpa using inv_mem hu) _

variable (P) in
/-- The `G`-set `colim_U P(G/U)` attached to a presheaf on open orbits, with `g` acting through
the orbit isomorphisms `G/gUg⁻¹ ≅ G/U`. -/
def germAction : SingleObj G ⥤ Type u where
  obj _ := Quotient (germSetoid P)
  map g := ↾(Quotient.map (germAct P g) (fun _ _ h => germAct_congr g h))
  map_id _ := by
    ext q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound (germAct_one p)
  map_comp f g := by
    ext q
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound (germAct_mul g f p)

theorem germAction_act_mk (g : G) (p : Σ U : OpenOrbit G, P.obj (op U)) :
    CompactOrbitTests.act (germAction P) g (Quotient.mk (germSetoid P) p) =
      Quotient.mk (germSetoid P) (germAct P g p) :=
  rfl

/-- The action on `colim_U P(G/U)` is continuous for the discrete topology: the class of a
section over `G/U` is fixed by the open subgroup `U`. -/
theorem discreteContinuous_germAction : discreteContinuous G (germAction P) := by
  intro q
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  let : TopologicalSpace (Carrier (germAction P)) := ⊥
  have : DiscreteTopology (Carrier (germAction P)) := ⟨rfl⟩
  refine continuous_discrete_rng.mpr fun b => isOpen_iff_mem_nhds.mpr fun g₀ hg₀ => ?_
  have hopen : IsOpen ((fun g : G => g₀⁻¹ * g) ⁻¹' (p.1.subgroup : Set G)) :=
    p.1.subgroup.isOpen.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun g hg => ?_
  have hg' : g₀⁻¹ * g ∈ p.1.subgroup := hg
  have hfix : CompactOrbitTests.act (germAction P) (g₀⁻¹ * g) (Quotient.mk (germSetoid P) p) =
      Quotient.mk (germSetoid P) p := Quotient.sound (germAct_of_mem p hg')
  have hg₀' : CompactOrbitTests.act (germAction P) g₀ (Quotient.mk (germSetoid P) p) = b := hg₀
  change CompactOrbitTests.act (germAction P) g (Quotient.mk (germSetoid P) p) = b
  exact ((congrArg (fun k => CompactOrbitTests.act (germAction P) k (Quotient.mk (germSetoid P) p))
    (mul_inv_cancel_left g₀ g).symm).trans
      ((CompactOrbitTests.act_mul (germAction P) g₀ (g₀⁻¹ * g) _).trans
        (congrArg (CompactOrbitTests.act (germAction P) g₀) hfix))).trans hg₀'

variable (P) in
/-- The continuous discrete `G`-set `colim_U P(G/U)` attached to a presheaf on open orbits. -/
def sheafAction : (discreteContinuous G).FullSubcategory :=
  ⟨germAction P, discreteContinuous_germAction⟩

variable (P) in
/-- The class of a section over `G/V`, as a `V`-fixed point of `colim_U P(G/U)`. -/
def germFixed (V : OpenOrbit G) (x : P.obj (op V)) :
    FixedPoints (sheafAction P).obj V.subgroup.toSubgroup :=
  ⟨Quotient.mk (germSetoid P) ⟨V, x⟩, fun _ hv => Quotient.sound (germAct_of_mem ⟨V, x⟩ hv)⟩

theorem germFixed_injective (hP : Presieve.IsSheaf (atomicTopology G) P) (V : OpenOrbit G) :
    Function.Injective (germFixed P V) := by
  intro x y h
  have hr : germSetoid P ⟨V, x⟩ ⟨V, y⟩ := Quotient.exact (congrArg Subtype.val h)
  have hV : ∀ w ∈ V.subgroup, (1 : G)⁻¹ * w * 1 ∈ V.subgroup := fun w hw => by simpa using hw
  have := transport_eq_of_germSetoid hP hr V hV hV
  rwa [transport_one_self, transport_one_self] at this

theorem germFixed_surjective (hP : Presieve.IsSheaf (atomicTopology G) P) (V : OpenOrbit G) :
    Function.Surjective (germFixed P V) := by
  rintro ⟨q, hq⟩
  obtain ⟨⟨U, x⟩, rfl⟩ := Quotient.exists_rep q
  have hWU : ∀ w ∈ (OpenOrbit.inf U V).subgroup, (1 : G)⁻¹ * w * 1 ∈ U.subgroup :=
    fun w hw => by simpa using hw.1
  have hWV : ∀ w ∈ (OpenOrbit.inf U V).subgroup, (1 : G)⁻¹ * w * 1 ∈ V.subgroup :=
    fun w hw => by simpa using hw.2
  have hWW : ∀ w ∈ (OpenOrbit.inf U V).subgroup,
      (1 : G)⁻¹ * w * 1 ∈ (OpenOrbit.inf U V).subgroup := fun w hw => by simpa using hw
  obtain ⟨y, hy⟩ : ∃ y : P.obj (op (OpenOrbit.inf U V)), y = transport P 1 hWU x := ⟨_, rfl⟩
  have hyx : germSetoid P ⟨OpenOrbit.inf U V, y⟩ ⟨U, x⟩ :=
    ⟨OpenOrbit.inf U V, hWW, hWU, (transport_one_self hWW y).trans hy⟩
  have hfixed : ∀ v ∈ V.subgroup,
      germSetoid P (germAct P v ⟨OpenOrbit.inf U V, y⟩) ⟨OpenOrbit.inf U V, y⟩ := by
    intro v hv
    have h1 : germSetoid P (germAct P v ⟨OpenOrbit.inf U V, y⟩) (germAct P v ⟨U, x⟩) :=
      germAct_congr v hyx
    have h2 : germSetoid P (germAct P v ⟨U, x⟩) ⟨U, x⟩ := Quotient.exact (hq v hv)
    exact (germSetoid P).trans h1 ((germSetoid P).trans h2 ((germSetoid P).symm hyx))
  obtain ⟨z, hz⟩ := exists_transport_one_eq hP hWV y (by
    intro T a b ha hb hab
    have hT₂ : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈
        (OpenOrbit.conj (a⁻¹ * b) (OpenOrbit.inf U V)).subgroup := by
      intro t ht
      have hb' := hb t ht
      change (a⁻¹ * b)⁻¹ * (a⁻¹ * t * a) * (a⁻¹ * b) ∈ (OpenOrbit.inf U V).subgroup
      have he : (a⁻¹ * b)⁻¹ * (a⁻¹ * t * a) * (a⁻¹ * b) = b⁻¹ * t * b := by group
      rw [he]
      exact hb'
    have hT₁ : ∀ t ∈ T.subgroup, a⁻¹ * t * a ∈
        (OpenOrbit.inf (OpenOrbit.conj (a⁻¹ * b) (OpenOrbit.inf U V))
          (OpenOrbit.inf U V)).subgroup := fun t ht => ⟨hT₂ t ht, ha t ht⟩
    have k₁ : ∀ w ∈ (OpenOrbit.inf (OpenOrbit.conj (a⁻¹ * b) (OpenOrbit.inf U V))
        (OpenOrbit.inf U V)).subgroup,
        (1 : G)⁻¹ * w * 1 ∈ (OpenOrbit.conj (a⁻¹ * b) (OpenOrbit.inf U V)).subgroup :=
      fun w hw => by simpa using ((OpenOrbit.mem_inf _ _ _).mp hw).1
    have k₂ : ∀ w ∈ (OpenOrbit.inf (OpenOrbit.conj (a⁻¹ * b) (OpenOrbit.inf U V))
        (OpenOrbit.inf U V)).subgroup,
        (1 : G)⁻¹ * w * 1 ∈ (OpenOrbit.inf U V).subgroup :=
      fun w hw => by simpa using ((OpenOrbit.mem_inf _ _ _).mp hw).2
    have key : transport P 1 k₁ (transport P (a⁻¹ * b) (fun _ hw => hw) y) = transport P 1 k₂ y :=
      transport_eq_of_germSetoid hP (hfixed (a⁻¹ * b) hab) _ k₁ k₂
    calc transport P a ha y
        = transport P a hT₁ (transport P 1 k₂ y) :=
          (transport_transport_congr _ _ _ _ _ _ (by simp) _).symm
      _ = transport P a hT₁ (transport P 1 k₁ (transport P (a⁻¹ * b) (fun _ hw => hw) y)) :=
          congrArg (transport P a hT₁) key.symm
      _ = transport P a hT₂ (transport P (a⁻¹ * b) (fun _ hw => hw) y) :=
          transport_transport_congr _ _ _ _ _ _ (by simp) _
      _ = transport P b hb y := transport_transport_congr _ _ _ _ _ _ (by simp) _)
  refine ⟨z, Subtype.ext ?_⟩
  change Quotient.mk (germSetoid P) ⟨V, z⟩ = Quotient.mk (germSetoid P) ⟨U, x⟩
  refine Quotient.sound ((germSetoid P).trans ?_ hyx)
  exact ⟨OpenOrbit.inf U V, hWV, hWW, hz.trans (transport_one_self hWW y).symm⟩

theorem germFixed_naturality {U V : OpenOrbit G} (f : U ⟶ V) (x : P.obj (op V)) :
    germFixed P U (P.map f.op x) =
      ((openOrbitFixedPoints G).obj (sheafAction P)).map f.op (germFixed P V x) := by
  obtain ⟨g, hg, rfl⟩ := OpenOrbit.exists_eq_homOfConj f
  apply Subtype.ext
  change _ = (((openOrbitFixedPointsObj (sheafAction P)).map (OpenOrbit.homOfConj g hg).op)
    (germFixed P V x)).val
  rw [openOrbitFixedPointsObj_map_val]
  change Quotient.mk (germSetoid P) ⟨U, transport P g hg x⟩ =
    Quotient.mk (germSetoid P) (germAct P g ⟨V, x⟩)
  refine Quotient.sound ⟨U, fun w hw => by simpa using hw, fun w hw => ?_, ?_⟩
  · have := hg w hw
    simpa [germAct] using this
  · exact transport_transport_eq _ _ _ _ _ _ _ _ (by simp) _

/-- An atomic sheaf `P` on open orbits is the fixed-point presheaf of the continuous discrete
`G`-set `colim_U P(G/U)`. -/
noncomputable def sheafActionIso (hP : Presieve.IsSheaf (atomicTopology G) P) :
    (openOrbitFixedPoints G).obj (sheafAction P) ≅ P :=
  (NatIso.ofComponents
    (fun V => (Equiv.ofBijective (germFixed P V.unop)
      ⟨germFixed_injective hP V.unop, germFixed_surjective hP V.unop⟩).toIso)
    (fun {V U} f => by
      ext x
      exact germFixed_naturality f.unop x)).symm

@[simp]
theorem sheafActionIso_inv_app (hP : Presieve.IsSheaf (atomicTopology G) P) (V : OpenOrbit G)
    (x : P.obj (op V)) :
    (sheafActionIso hP).inv.app (op V) x = germFixed P V x :=
  rfl

/-- **Essential image of the open-orbit fixed-point presheaf functor.** A presheaf on the
category of open orbits of `G` is the fixed-point presheaf of a continuous discrete `G`-set if and
only if it is a sheaf for the atomic topology. -/
theorem essImage_openOrbitFixedPoints_iff (P : (OpenOrbit G)ᵒᵖ ⥤ Type u) :
    (openOrbitFixedPoints G).essImage P ↔ Presieve.IsSheaf (atomicTopology G) P := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact Presieve.isSheaf_iso (atomicTopology G) e (isSheaf_openOrbitFixedPointsObj X)
  · intro hP
    exact ⟨sheafAction P, ⟨sheafActionIso hP⟩⟩

/-- The continuous discrete `G`-set recovered from the fixed-point presheaf of `X` is `X`. -/
noncomputable def sheafActionFixedPointsIso (X : (discreteContinuous G).FullSubcategory) :
    sheafAction ((openOrbitFixedPoints G).obj X) ≅ X :=
  fullyFaithful_openOrbitFixedPoints.preimageIso
    (sheafActionIso (isSheaf_openOrbitFixedPointsObj X))

/-- The presheaf represented by an open orbit `G/V` is the fixed-point presheaf of the continuous
discrete `G`-set `G/V`. -/
def yonedaIsoFixedPoints (V : OpenOrbit G) :
    yoneda.obj V ≅ (openOrbitFixedPoints G).obj (openOrbitObj G V) :=
  NatIso.ofComponents
    (fun U => ((fullyFaithful_openOrbitInclusion G).homEquiv (X := U.unop) (Y := V)).toIso)
    (fun _ => rfl) ≪≫ openOrbitYonedaObjIsoFixedPoints (openOrbitObj G V)

/-- Representable presheaves on open orbits are sheaves for the atomic topology. -/
theorem isSheaf_yoneda_obj (V : OpenOrbit G) :
    Presieve.IsSheaf (atomicTopology G) (yoneda.obj V) :=
  Presieve.isSheaf_iso (atomicTopology G) (yonedaIsoFixedPoints V).symm
    (isSheaf_openOrbitFixedPointsObj (openOrbitObj G V))

instance : (atomicTopology G).Subcanonical :=
  GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ isSheaf_yoneda_obj

end SheafToAction

section Equivalence

variable (G) [ContinuousMul G]

/-- The fixed-point presheaf functor, as a functor from continuous discrete `G`-sets to sheaves
of sets on the category of open orbits with the atomic topology. -/
def openOrbitSheaf : (discreteContinuous G).FullSubcategory ⥤ Sheaf (atomicTopology G) (Type u) :=
  ObjectProperty.lift _ (openOrbitFixedPoints G)
    (fun X => (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_openOrbitFixedPointsObj X))

/-- The sheaf-valued fixed-point functor is fully faithful. -/
def fullyFaithful_openOrbitSheaf : (openOrbitSheaf G).FullyFaithful where
  preimage f := fullyFaithful_openOrbitFixedPoints.preimage f.hom
  map_preimage f :=
    ObjectProperty.hom_ext _ (fullyFaithful_openOrbitFixedPoints.map_preimage f.hom)
  preimage_map f := fullyFaithful_openOrbitFixedPoints.preimage_map f

instance : (openOrbitSheaf G).Full := (fullyFaithful_openOrbitSheaf G).full

instance : (openOrbitSheaf G).Faithful := (fullyFaithful_openOrbitSheaf G).faithful

instance : (openOrbitSheaf G).EssSurj where
  mem_essImage F := by
    have hF : Presieve.IsSheaf (atomicTopology G) F.obj :=
      (isSheaf_iff_isSheaf_of_type _ _).mp F.property
    exact ⟨sheafAction F.obj, ⟨ObjectProperty.isoMk _ (sheafActionIso hF)⟩⟩

instance : (openOrbitSheaf G).IsEquivalence where

/-- **Continuous discrete `G`-sets are the sheaves of sets on open orbits for the atomic
topology**, through the fixed-point presheaf `X ↦ (U ↦ X^U)`. -/
noncomputable def openOrbitSheafEquivalence :
    (discreteContinuous G).FullSubcategory ≌ Sheaf (atomicTopology G) (Type u) :=
  (openOrbitSheaf G).asEquivalence

@[simp]
theorem openOrbitSheafEquivalence_functor :
    (openOrbitSheafEquivalence G).functor = openOrbitSheaf G :=
  rfl

/-- The equivalence composed with the inclusion of sheaves into presheaves is the fixed-point
presheaf functor. -/
theorem openOrbitSheaf_comp_sheafToPresheaf :
    openOrbitSheaf G ⋙ sheafToPresheaf (atomicTopology G) (Type u) = openOrbitFixedPoints G :=
  rfl

end Equivalence

end HigherToposTheory.OpenOrbitPresheaf

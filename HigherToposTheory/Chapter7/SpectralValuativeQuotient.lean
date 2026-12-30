module

public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.WithTopology

/-!
# Universal separated quotient of a spectral valuative space

Topological prerequisite to the Zariski–Riemann and Berkovich space discussion
leading into [HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
(see also Achinger, *Rigid geometry* §12.5, Definitions 12.5.6–12.5.12).

## Summary

Starting from a sober (`[QuasiSober X]` `[T0Space X]`, or the explicit unbundled
predicate `GenericExists X`) space `X` whose generizations at every point form a
chain (`GenerizationsChain X`):

1. **Maximal generizations (`center`)**: For each `x : X`, the set `{a : X | a ⤳ x}`
   of generizations of `x` is irreducible (`gen_irred`), so its closure admits a
   generic point `center H L x`. This point is a generization of `x` that specializes
   to every generization of `x` (`center_self`, `center_spec`), is maximal with respect
   to generization (`center_maximal`), and is uniquely determined in a `T0Space`
   (`center_unique`). Two points have the same maximal generization if and only if
   they share a common generization (`center_eq_iff`).
2. **Universal separated quotient (`Space`, `proj`, `lift`)**: Quotienting `X` by the
   kernel of `center H L` yields a quotient space `Space H L` through which every
   continuous map from `X` to a `T1Space` (in particular, any Hausdorff space) factors
   uniquely (`lift`, `lift_proj`, `lift_unique`, `continuousMapEquiv`).
3. **Closed relation and compact Hausdorff separation**: Given a compact patch
   refinement (`PatchBasis p`) — supplied for every Mathlib `SpectralSpace` by
   `WithConstructibleTopology X` (`spectral_patchBasis`) — the common-generization
   relation is closed (`common_closed`, `spectral_common_closed`), the quotient map
   is closed (`isClosedMap_of_isClosed_relation`, `spectral_proj_isClosedMap`), and
   `Space H L` is compact Hausdorff (`quotient_compact_t2`, `spectral_quotient_compact_t2`).
   Any surjective continuous map to a Hausdorff space that separates the maximal-generization
   classes identifies that target homeomorphically with `Space H L`
   (`homeomorphOfSeparatingSurjective`).
4. **Fibers and actual `TopCat` point-pullbacks**: Every fiber of `proj H L` — and
   more generally every nonempty fiber of a continuous map `p : C(X, Y)` to a `T1Space`
   separating maximal-generization classes — has a unique generic point (`fiber_generic`,
   `actualFiber_generic`), is topologically contractible (`contractible_fiber`,
   `actualPullback_contractible`), and is irreducible (`irreducible_fiber`,
   `actualPullback_irreducible`), transported to the categorical pullback
   `pullback (nativeMap p) (pointMap y)` in `TopCat` via `fiberHomeo`.

## Scope boundary

This module is purely topological. It does **not** identify `Space H L` with the
spectrum of bounded multiplicative seminorms of an affinoid algebra, nor does it
prove proper base change, sheaf-theoretic stalk identifications, or HTT
Proposition 7.3.6.10.
-/

public section

open Set Topology CategoryTheory CategoryTheory.Limits

universe u v w

namespace HigherToposTheory.SpectralValuativeQuotient

section MaximalGenerization

variable {X : Type u} [TopologicalSpace X]

/-- Unbundled generic-point condition, equivalent to Mathlib's `QuasiSober`. -/
@[expose]
def GenericExists (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, IsIrreducible s → IsClosed s → ∃ a, closure ({a} : Set X) = s

/-- Every Mathlib `QuasiSober` space satisfies `GenericExists`. -/
theorem genericExists_of_quasiSober [QuasiSober X] : GenericExists X :=
  fun _ hIrred hClosed ↦ QuasiSober.sober hIrred hClosed

/-- `GenericExists` is equivalent to Mathlib's `QuasiSober`. -/
theorem genericExists_iff_quasiSober : GenericExists X ↔ QuasiSober X :=
  ⟨fun h ↦ ⟨fun hIrred hClosed ↦ h _ hIrred hClosed⟩, fun _ ↦ genericExists_of_quasiSober⟩

/-- Valuative order condition: the generizations of every point form a chain under
specialization. -/
@[expose]
def GenerizationsChain (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {x a b : X}, a ⤳ x → b ⤳ x → a ⤳ b ∨ b ⤳ a

variable (H : GenericExists X) (L : GenerizationsChain X)

include L in
/-- The set of generizations of a point in a space satisfying `GenerizationsChain`
is irreducible. -/
theorem gen_irred (x : X) : IsIrreducible {a : X | a ⤳ x} := by
  refine ⟨⟨x, specializes_rfl⟩, ?_⟩
  rintro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  obtain h | h := L ha hb
  · exact ⟨a, ha, hau, h.mem_open hv hbv⟩
  · exact ⟨b, hb, h.mem_open hu hau, hbv⟩

/-- The maximal generization of `x`, constructed as a generic point of the closure of
its chain of generizations. -/
@[expose]
noncomputable def center (x : X) : X :=
  (H _ ((gen_irred L x).closure) isClosed_closure).choose

/-- `center H L x` specializes to every generization of `x`. -/
theorem center_spec (x : X) {a : X} (ha : a ⤳ x) : center H L x ⤳ a := by
  apply specializes_iff_mem_closure.mpr
  have hc := (H _ ((gen_irred L x).closure) isClosed_closure).choose_spec
  change closure ({center H L x} : Set X) = closure {a : X | a ⤳ x} at hc
  rw [hc]
  exact subset_closure ha

/-- `center H L x` is itself a generization of `x`. -/
theorem center_self (x : X) : center H L x ⤳ x :=
  center_spec H L x specializes_rfl

variable [T0Space X]

/-- In a `T0Space`, `center H L x` has no proper generizations. -/
theorem center_maximal (x g : X) (hg : g ⤳ center H L x) : g = center H L x :=
  (hg.antisymm (center_spec H L x (hg.trans (center_self H L x)))).eq

/-- In a `T0Space`, `center H L x` is the unique maximal generization of `x`. -/
theorem center_unique (x g : X) (hgx : g ⤳ x) (hmax : ∀ a, a ⤳ x → g ⤳ a) :
    g = center H L x :=
  ((hmax _ (center_self H L x)).antisymm (center_spec H L x hgx)).eq

/-- Specialization preserves maximal generizations. -/
theorem center_eq_of_spec {x y : X} (h : x ⤳ y) : center H L x = center H L y := by
  have h' := center_spec H L y ((center_self H L x).trans h)
  exact ((center_spec H L x (h'.trans (center_self H L x))).antisymm h').eq

/-- `center H L` is idempotent. -/
theorem center_center (x : X) : center H L (center H L x) = center H L x :=
  center_eq_of_spec H L (center_self H L x)

/-- Two points have the same maximal generization if and only if they admit a common
generization. -/
theorem center_eq_iff (x y : X) :
    center H L x = center H L y ↔ ∃ z, z ⤳ x ∧ z ⤳ y := by
  constructor
  · intro h
    exact ⟨_, center_self H L x, h ▸ center_self H L y⟩
  · rintro ⟨z, hx, hy⟩
    exact (center_eq_of_spec H L hx).symm.trans (center_eq_of_spec H L hy)

/-- The image of `center H L` is precisely the set of maximal generizations (points
with no proper generization). -/
theorem range_center_eq_maximalGenerizations :
    Set.range (center H L) = {g : X | ∀ a, a ⤳ g → a = g} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩ a ha
    exact center_maximal H L x a ha
  · intro hg
    exact ⟨g, hg _ (center_self H L g)⟩

/-- The separated quotient of `X` by equality of maximal generizations. -/
abbrev Space := Quotient (Setoid.ker (center H L))

/-- The quotient projection from `X` to `Space H L`. -/
@[expose]
noncomputable def proj : X → Space H L := Quotient.mk _

omit [T0Space X] in
theorem proj_eq {x y : X} : proj H L x = proj H L y ↔ center H L x = center H L y :=
  Quotient.eq

theorem proj_eq_iff {x y : X} : proj H L x = proj H L y ↔ ∃ z, z ⤳ x ∧ z ⤳ y :=
  (proj_eq H L).trans (center_eq_iff H L x y)

theorem proj_spec {x y : X} (h : x ⤳ y) : proj H L x = proj H L y :=
  (proj_eq H L).mpr (center_eq_of_spec H L h)

omit [T0Space X] in
theorem proj_cont : Continuous (proj H L) :=
  continuous_quotient_mk'

omit [T0Space X] in
theorem proj_surj : Function.Surjective (proj H L) :=
  Quotient.mk_surjective

omit [T0Space X] in
theorem isQuotientMap_proj : IsQuotientMap (proj H L) :=
  isQuotientMap_quotient_mk'

/-- The quotient projection packaged as a continuous map. -/
@[expose]
noncomputable def projMap : C(X, Space H L) :=
  ⟨proj H L, proj_cont H L⟩

/-- The canonical set-theoretic section assigning to each quotient class its maximal
generization in `X`. -/
@[expose]
noncomputable def genericOf : Space H L → X :=
  Quotient.lift (center H L) (fun _ _ h ↦ h)

omit [T0Space X] in
@[simp]
theorem genericOf_proj (x : X) : genericOf H L (proj H L x) = center H L x := rfl

@[simp]
theorem proj_genericOf (q : Space H L) : proj H L (genericOf H L q) = q := by
  obtain ⟨x, rfl⟩ := proj_surj H L q
  exact proj_spec H L (center_self H L x)

omit [T0Space X] in
/-- For every point `x` in the fiber over `q`, `genericOf H L q` specializes to `x`. -/
theorem fiber_generic (q : Space H L) (x : X) (hx : proj H L x = q) :
    genericOf H L q ⤳ x := by
  subst q
  exact center_self H L x

section UniversalProperty

variable {Y : Type v} [TopologicalSpace Y] [T1Space Y]

/-- Every continuous map from `X` to a `T1Space` (in particular, any Hausdorff space)
descends to a continuous map on `Space H L`. -/
@[expose]
noncomputable def lift (g : C(X, Y)) : C(Space H L, Y) where
  toFun := Quotient.lift g (by
    intro x y h
    obtain ⟨z, hx, hy⟩ := (center_eq_iff H L x y).mp h
    exact ((hx.map g.continuous).eq).symm.trans (hy.map g.continuous).eq)
  continuous_toFun := continuous_quot_lift _ g.continuous

@[simp]
theorem lift_proj (g : C(X, Y)) (x : X) : lift H L g (proj H L x) = g x := rfl

/-- Uniqueness of the factorization through `proj H L`. -/
theorem lift_unique (g : C(X, Y)) (G : C(Space H L, Y)) (h : ∀ x, G (proj H L x) = g x) :
    G = lift H L g := by
  ext y
  obtain ⟨x, rfl⟩ := proj_surj H L y
  exact h x

/-- Universal property of `Space H L`: precomposition with `projMap H L` identifies
continuous maps `Space H L → Y` with continuous maps `X → Y` for any `T1Space Y`. -/
@[expose]
noncomputable def continuousMapEquiv : C(Space H L, Y) ≃ C(X, Y) where
  toFun G := G.comp (projMap H L)
  invFun := lift H L
  left_inv G := (lift_unique H L (G.comp (projMap H L)) G (fun _ ↦ rfl)).symm
  right_inv g := by ext x; rfl

end UniversalProperty

end MaximalGenerization

section ClosedRelation

variable {X : Type u} {W : Type v} [TopologicalSpace X] [TopologicalSpace W]

private theorem closed_proj [CompactSpace W] {S : Set (X × W)} (h : IsClosed S) :
    IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S h

/-- An explicit interface to the constructible (patch) topology: a parameter space
surjecting onto `X` such that every open neighborhood shrinks to an open set whose
preimage is closed. -/
structure PatchBasis (p : W → X) : Prop where
  surj : Function.Surjective p
  basis : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsClosed (p ⁻¹' V)

/-- Every Mathlib `PrespectralSpace` admits a `PatchBasis` via the identity map from
`WithConstructibleTopology X`. -/
theorem spectral_patchBasis [PrespectralSpace X] :
    PatchBasis (WithTopology.ofTopology (t := constructibleTopology X)) where
  surj := WithTopology.ofTopology_surjective _
  basis x U hU hx := by
    obtain ⟨V, ⟨hVopen, hVcomp⟩, hxV, hVU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hx hU
    refine ⟨V, hVopen, hxV, hVU, ?_⟩
    rw [WithConstructibleTopology.isClosed_iff]
    exact hVcomp.isClosed_constructibleTopology_of_isOpen hVopen

private theorem genRel_closed {p : W → X} (h : PatchBasis p) :
    IsClosed {z : X × W | p z.2 ⤳ z.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, w⟩ hn
  change ¬ p w ⤳ x at hn
  rw [specializes_iff_forall_open] at hn
  push Not at hn
  obtain ⟨U, ho, hx, hno⟩ := hn
  obtain ⟨V, hv, hxv, hsub, hpc⟩ := h.basis x U ho hx
  refine ⟨V ×ˢ (p ⁻¹' V)ᶜ, ?_, hv.prod hpc.isOpen_compl, ⟨hxv, fun a ↦ hno (hsub a)⟩⟩
  rintro ⟨y, t⟩ ht hg
  exact ht.2 (hg.mem_open hv ht.1)

/-- Given a compact `PatchBasis`, the common-generization relation is closed in `X × X`. -/
theorem common_closed [CompactSpace W] {p : W → X} (h : PatchBasis p) :
    IsClosed {z : X × X | ∃ w : X, w ⤳ z.1 ∧ w ⤳ z.2} := by
  let C : Set ((X × X) × W) := {t | p t.2 ⤳ t.1.1 ∧ p t.2 ⤳ t.1.2}
  have c1 : Continuous (fun t : (X × X) × W ↦ (t.1.1, t.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have c2 : Continuous (fun t : (X × X) × W ↦ (t.1.2, t.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hc : IsClosed C :=
    ((genRel_closed h).preimage c1).inter ((genRel_closed h).preimage c2)
  have e : Prod.fst '' C = {z : X × X | ∃ w : X, w ⤳ z.1 ∧ w ⤳ z.2} := by
    ext t
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨p b, hab⟩
    · rintro ⟨x, hx⟩
      obtain ⟨w, rfl⟩ := h.surj x
      exact ⟨(t, w), hx, rfl⟩
  rw [← e]
  exact closed_proj hc

/-- For any Mathlib `SpectralSpace`, the common-generization relation is closed in `X × X`. -/
theorem spectral_common_closed [SpectralSpace X] :
    IsClosed {z : X × X | ∃ w : X, w ⤳ z.1 ∧ w ⤳ z.2} :=
  common_closed (p := WithTopology.ofTopology (t := constructibleTopology X)) spectral_patchBasis

end ClosedRelation

section HausdorffQuotient

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
  {q : X → Y} (hq : IsQuotientMap q) (rel : IsClosed {z : X × X | q z.1 = q z.2})

include hq rel in
/-- A quotient map out of a compact space whose equivalence relation is closed is a
closed map. -/
theorem isClosedMap_of_isClosed_relation : IsClosedMap q := by
  intro F hF
  apply hq.isClosed_preimage.mp
  have e : q ⁻¹' (q '' F) =
      Prod.fst '' ({z : X × X | q z.1 = q z.2} ∩ (Prod.snd ⁻¹' F)) := by
    ext x
    constructor
    · rintro ⟨y, hf, he⟩
      exact ⟨(x, y), ⟨he.symm, hf⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨he, hf⟩, rfl⟩
      exact ⟨v, hf, he.symm⟩
  rw [e]
  exact closed_proj (rel.inter (hF.preimage continuous_snd))

include hq rel in
/-- The quotient of a compact space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_of_isClosed_relation : T2Space Y := by
  constructor
  intro a b ne
  obtain ⟨x, rfl⟩ := hq.surjective a
  obtain ⟨y, rfl⟩ := hq.surjective b
  let F (x : X) := {t : X | q t = q x}
  have compactF (x : X) : IsCompact (F x) :=
    (rel.preimage (continuous_id.prodMk (continuous_const : Continuous (fun _ : X ↦ x)))).isCompact
  have dis : F x ×ˢ F y ⊆ {z : X × X | q z.1 = q z.2}ᶜ :=
    fun _ h e ↦ ne (h.1.symm.trans (e.trans h.2))
  obtain ⟨u, v, hu, hv, hx, hy, hd⟩ :=
    generalized_tube_lemma (compactF x) (compactF y) rel.isOpen_compl dis
  let U := (q '' uᶜ)ᶜ
  let V := (q '' vᶜ)ᶜ
  have hU : IsOpen U :=
    (isClosedMap_of_isClosed_relation hq rel _ hu.isClosed_compl).isOpen_compl
  have hV : IsOpen V :=
    (isClosedMap_of_isClosed_relation hq rel _ hv.isClosed_compl).isOpen_compl
  have hxu : q x ∈ U := by rintro ⟨t, ht, he⟩; exact ht (hx he)
  have hyv : q y ∈ V := by rintro ⟨t, ht, he⟩; exact ht (hy he)
  refine ⟨U, V, hU, hV, hxu, hyv, Set.disjoint_left.mpr ?_⟩
  intro z hz1 hz2
  obtain ⟨w, rfl⟩ := hq.surjective z
  have hw1 : w ∈ u := Classical.byContradiction (fun h ↦ hz1 ⟨w, h, rfl⟩)
  have hw2 : w ∈ v := Classical.byContradiction (fun h ↦ hz2 ⟨w, h, rfl⟩)
  exact hd (show (w, w) ∈ u ×ˢ v from ⟨hw1, hw2⟩) rfl

end HausdorffQuotient

section SpectralQuotient

variable {X : Type u} {W : Type v} [TopologicalSpace X] [T0Space X] [TopologicalSpace W]
  (H : GenericExists X) (L : GenerizationsChain X)

/-- Under a compact `PatchBasis`, the maximal-generization quotient of a compact sober
valuative space is compact Hausdorff. -/
theorem quotient_compact_t2 [CompactSpace X] [CompactSpace W] {p : W → X} (h : PatchBasis p) :
    CompactSpace (Space H L) ∧ T2Space (Space H L) := by
  have e : {z : X × X | proj H L z.1 = proj H L z.2} = {z | ∃ w : X, w ⤳ z.1 ∧ w ⤳ z.2} := by
    ext z
    exact proj_eq_iff H L
  refine ⟨inferInstance, t2Space_of_isClosed_relation (q := proj H L)
    isQuotientMap_quotient_mk' ?_⟩
  rw [e]
  exact common_closed h

/-- Under a compact `PatchBasis`, the quotient map `proj H L` is closed. -/
theorem proj_isClosedMap [CompactSpace X] [CompactSpace W] {p : W → X} (h : PatchBasis p) :
    IsClosedMap (proj H L) := by
  have e : {z : X × X | proj H L z.1 = proj H L z.2} = {z | ∃ w : X, w ⤳ z.1 ∧ w ⤳ z.2} := by
    ext z
    exact proj_eq_iff H L
  exact isClosedMap_of_isClosed_relation (q := proj H L) isQuotientMap_quotient_mk'
    (e ▸ common_closed h)

/-- Any surjective continuous map from a compact sober valuative space to a Hausdorff
space that separates maximal-generization classes induces a homeomorphism from
`Space H L` onto the target. -/
@[expose]
noncomputable def homeomorphOfSeparatingSurjective [CompactSpace X]
    {Y : Type w} [TopologicalSpace Y] [T2Space Y] (p : C(X, Y))
    (hsurj : Function.Surjective p)
    (hsep : ∀ a b : X, p a = p b → proj H L a = proj H L b) :
    Space H L ≃ₜ Y := by
  have hbij : Function.Bijective (lift H L p) := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := proj_surj H L q₁
      obtain ⟨b, rfl⟩ := proj_surj H L q₂
      exact hsep a b hq
    · intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨proj H L x, rfl⟩
  exact (lift H L p).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)

@[simp]
theorem homeomorphOfSeparatingSurjective_proj [CompactSpace X]
    {Y : Type w} [TopologicalSpace Y] [T2Space Y] (p : C(X, Y))
    (hsurj : Function.Surjective p)
    (hsep : ∀ a b : X, p a = p b → proj H L a = proj H L b) (x : X) :
    homeomorphOfSeparatingSurjective H L p hsurj hsep (proj H L x) = p x := rfl

end SpectralQuotient

section SpectralSpaceAdapter

variable {X : Type u} [TopologicalSpace X]

/-- For any Mathlib `SpectralSpace` whose generizations form a chain, the separated
quotient `Space` is compact Hausdorff. -/
theorem spectral_quotient_compact_t2 [SpectralSpace X] (L : GenerizationsChain X) :
    CompactSpace (Space (genericExists_of_quasiSober (X := X)) L) ∧
      T2Space (Space (genericExists_of_quasiSober (X := X)) L) :=
  quotient_compact_t2 (genericExists_of_quasiSober (X := X)) L spectral_patchBasis

/-- For any Mathlib `SpectralSpace` whose generizations form a chain, the quotient map
is closed. -/
theorem spectral_proj_isClosedMap [SpectralSpace X] (L : GenerizationsChain X) :
    IsClosedMap (proj (genericExists_of_quasiSober (X := X)) L) :=
  proj_isClosedMap (genericExists_of_quasiSober (X := X)) L spectral_patchBasis

end SpectralSpaceAdapter

section Fibers

/-- Any topological space with a generic point is topologically contractible (via the
jump homotopy at time `0`). This is an actual topological contraction, not a claim
about sheaf shape. -/
theorem contractible_of_generic {T : Type u} [TopologicalSpace T] (g : T) (hg : ∀ t, g ⤳ t) :
    ContractibleSpace T := by
  classical
  apply (contractible_iff_id_nullhomotopic T).mpr
  use g
  let k : unitInterval × T → T := fun z ↦ if z.1 = 0 then z.2 else g
  refine ⟨⟨⟨k, ?_⟩, ?_, ?_⟩⟩
  · apply continuous_def.mpr
    intro U ho
    by_cases hgu : g ∈ U
    · have eq : k ⁻¹' U = (Prod.fst ⁻¹' ({0} : Set unitInterval)ᶜ) ∪ (Prod.snd ⁻¹' U) := by
        ext z
        by_cases ht : z.1 = 0 <;> simp [k, ht, hgu]
      rw [eq]
      exact (isClosed_singleton.isOpen_compl.preimage continuous_fst).union
        (ho.preimage continuous_snd)
    · have emp : U = ∅ := eq_empty_iff_forall_notMem.mpr (fun t ht ↦ hgu ((hg t).mem_open ho ht))
      simp [emp]
  · intro x
    simp [k]
  · intro x
    simp [k]

/-- Any topological space with a generic point is irreducible. -/
theorem irred_of_generic {T : Type u} [TopologicalSpace T] (g : T) (hg : ∀ t, g ⤳ t) :
    IrreducibleSpace T where
  toNonempty := ⟨g⟩
  isPreirreducible_univ := by
    rintro a b ha hb ⟨x, -, hx⟩ ⟨y, -, hy⟩
    exact ⟨g, trivial, (hg x).mem_open ha hx, (hg y).mem_open hb hy⟩

variable {X : Type u} [TopologicalSpace X] [T0Space X]
  (H : GenericExists X) (L : GenerizationsChain X)

/-- Every fiber of `proj H L` has a unique generic point. -/
theorem fiber_existsUnique_generic (q : Space H L) :
    ∃! a : {x : X // proj H L x = q}, ∀ b, a ⤳ b := by
  let a : {x : X // proj H L x = q} := ⟨genericOf H L q, proj_genericOf H L q⟩
  have ha (b : {x : X // proj H L x = q}) : a ⤳ b :=
    (subtype_specializes_iff a b).mpr (fiber_generic H L q b.val b.property)
  exact ⟨a, ha, fun b hb ↦ ((hb a).antisymm (ha b)).eq⟩

/-- Every fiber of `proj H L` is topologically contractible. -/
theorem contractible_fiber (q : Space H L) : ContractibleSpace {x : X // proj H L x = q} := by
  obtain ⟨a, ha, -⟩ := fiber_existsUnique_generic H L q
  exact contractible_of_generic a ha

/-- Every fiber of `proj H L` is irreducible. -/
theorem irreducible_fiber (q : Space H L) : IrreducibleSpace {x : X // proj H L x = q} := by
  obtain ⟨a, ha, -⟩ := fiber_existsUnique_generic H L q
  exact irred_of_generic a ha

end Fibers

section TopCatPullback

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The point morphism `∗ → Y` picking out `y : Y` in `TopCat`. -/
abbrev pointMap (y : Y) : TopCat.of PUnit.{u + 1} ⟶ TopCat.of Y :=
  TopCat.ofHom (ContinuousMap.const _ y)

/-- A continuous map `p : C(X, Y)` viewed as a morphism in `TopCat`. -/
abbrev nativeMap (p : C(X, Y)) : TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom p

/-- The pullback cone formed by the subspace fiber `{x : X // p x = y}` in `TopCat`. -/
@[expose]
def fiberPointCone (p : C(X, Y)) (y : Y) : PullbackCone (nativeMap p) (pointMap y) :=
  PullbackCone.mk (W := TopCat.of {x : X // p x = y})
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
    (by ext x; exact x.property)

/-- The subspace fiber cone is a categorical limit cone in `TopCat`. -/
@[expose]
def fiberPointIsLimit (p : C(X, Y)) (y : Y) : IsLimit (fiberPointCone p y) :=
  PullbackCone.isLimitAux' _ (by
    intro S
    let l : S.pt ⟶ TopCat.of {x : X // p x = y} := TopCat.ofHom
      ⟨fun a ↦ ⟨S.fst a, by simpa using! congr($S.condition a)⟩,
        S.fst.hom.continuous.subtype_mk (fun a ↦ by simpa using! congr($S.condition a))⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · ext x; rfl
    · ext x
    · intro m hm _
      ext x
      apply Subtype.ext
      exact congr($hm x))

/-- Canonical homeomorphism between the chosen categorical pullback `X ×_Y {y}` in
`TopCat` and the subspace fiber `{x : X // p x = y}`. -/
@[expose]
noncomputable def fiberHomeo (p : C(X, Y)) (y : Y) :
    (pullback (nativeMap p) (pointMap y) : TopCat) ≃ₜ {x : X // p x = y} :=
  TopCat.homeoOfIso ((limit.isLimit _).conePointUniqueUpToIso (fiberPointIsLimit p y))

variable (H : GenericExists X) (L : GenerizationsChain X) [T0Space X]

/-- Every categorical point-pullback of `projMap H L` is irreducible. -/
theorem projPullback_irreducible (q : Space H L) :
    IrreducibleSpace (pullback (nativeMap (projMap H L)) (pointMap q) : TopCat) :=
  (fiberHomeo (projMap H L) q).irreducibleSpace_iff.mpr (irreducible_fiber H L q)

/-- Every categorical point-pullback of `projMap H L` is topologically contractible. -/
theorem projPullback_contractible (q : Space H L) :
    ContractibleSpace (pullback (nativeMap (projMap H L)) (pointMap q) : TopCat) :=
  (fiberHomeo (projMap H L) q).symm.toHomotopyEquiv.contractibleSpace_iff.mp
    (contractible_fiber H L q)

/-- For any continuous map `p : C(X, Y)` into a `T1Space` that separates distinct
maximal-generization classes, every nonempty subspace fiber has a unique generic
point. No injectivity on `X` or continuous section is required. -/
theorem actualFiber_generic [T1Space Y] (p : C(X, Y))
    (hsep : ∀ a b : X, p a = p b → proj H L a = proj H L b) (y : Y) (hy : y ∈ Set.range p) :
    ∃! a : {x : X // p x = y}, ∀ b, a ⤳ b := by
  obtain ⟨x, rfl⟩ := hy
  let q := proj H L x
  let g := genericOf H L q
  have hg (b : X) (hb : proj H L b = q) : g ⤳ b := fiber_generic H L q b hb
  have hpg : p g = p x := ((hg x rfl).map p.continuous).eq
  let a : {b : X // p b = p x} := ⟨g, hpg⟩
  have ha (b : {b : X // p b = p x}) : a ⤳ b :=
    (subtype_specializes_iff a b).mpr (hg b (hsep _ _ b.property))
  exact ⟨a, ha, fun b hb ↦ ((hb a).antisymm (ha b)).eq⟩

/-- For any continuous map `p : C(X, Y)` into a `T1Space` separating distinct
maximal-generization classes, every nonempty categorical point-pullback `X ×_Y {y}`
in `TopCat` is irreducible. -/
theorem actualPullback_irreducible [T1Space Y] (p : C(X, Y))
    (hsep : ∀ a b : X, p a = p b → proj H L a = proj H L b) (y : Y) (hy : y ∈ Set.range p) :
    IrreducibleSpace (pullback (nativeMap p) (pointMap y) : TopCat) := by
  obtain ⟨a, ha, -⟩ := actualFiber_generic H L p hsep y hy
  exact (fiberHomeo p y).irreducibleSpace_iff.mpr (irred_of_generic a ha)

/-- For any continuous map `p : C(X, Y)` into a `T1Space` separating distinct
maximal-generization classes, every nonempty categorical point-pullback `X ×_Y {y}`
in `TopCat` is topologically contractible. -/
theorem actualPullback_contractible [T1Space Y] (p : C(X, Y))
    (hsep : ∀ a b : X, p a = p b → proj H L a = proj H L b) (y : Y) (hy : y ∈ Set.range p) :
    ContractibleSpace (pullback (nativeMap p) (pointMap y) : TopCat) := by
  obtain ⟨a, ha, -⟩ := actualFiber_generic H L p hsep y hy
  exact (fiberHomeo p y).symm.toHomotopyEquiv.contractibleSpace_iff.mp
    (contractible_of_generic a ha)

end TopCatPullback

end HigherToposTheory.SpectralValuativeQuotient

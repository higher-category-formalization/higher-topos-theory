module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Local-ring Krull height under étale maps

For a point `x` of a scheme `X`, write `ht(x)` for the Krull dimension of the local ring
`𝒪_{X,x}` ([DAG XI, Notation 2.14](https://www.math.ias.edu/~lurie/papers/DAG-XI.pdf#page=11)).
On scheme points `a ≤ b` means that `b` specializes to `a`, so Mathlib's
`ringKrullDim_stalk_eq_coheight` identifies `ht(x)` with `Order.coheight x` in `ℕ∞`.

The main results are:

* `coheight_eq_of_flat_of_locallyQuasiFinite`: a flat, locally quasi-finite morphism preserves
  the coheight of every point;
* `coheight_eq_of_etale` and `ringKrullDim_stalk_eq_of_etale`: an étale morphism preserves the
  height of every point, as a coheight and as the Krull dimension of the actual stalk;
* `height_eq_height_comap_of_etale`: the same for primes along an étale ring map, stated with
  `Ideal.height`;
* `mem_compl_iUnion_closure_of_coheight`: if `x` has finite height `n` and finitely many points
  `yᵢ ≠ x` have height at least `n` (possibly infinite), then `x` lies in the open complement of
  `⋃ᵢ closure {yᵢ}`;
* `etale_height_shrink`: the deletion step of
  [DAG XI, Lemma 2.20](https://www.math.ias.edu/~lurie/papers/DAG-XI.pdf#page=13) after an étale
  neighbourhood `X' → X` and an open `U ⊆ X'`. The point `x'` survives the deletion, and the
  deleted open restricts on `U` to the complement of the closures taken in `U`.

These are geometric inputs toward the Nisnevich variant of HTT Remark 7.2.4.22; they do not prove
that remark.

The morphism `f` is strictly monotone on points because its fibres are discrete, although it
need not be injective. Generalizations lift along a flat map. Together these are the hypotheses of
`Order.coheight_eq_of_strictMono`. For Noetherian rings, Mathlib's
`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown` gives the ring-level special case: the
fibre term vanishes for a flat, quasi-finite map. The results here need no Noetherian hypothesis.

In the deletion statement it is the finiteness of `n = coheight x` that is needed. The heights of
the forbidden points may be infinite. Without a finite `n` the statement fails: in
`k[t₀, t₁, …]` the primes `(t₁, t₂, …) ⊊ (t₀, t₁, …)` both have infinite height, but the larger
one lies in the closure of the smaller one.

Yonoha, the author of Hub #4101, sketched the module there. The proofs are adapted as follows.

* Adapted from [Yonoha's scheme-level draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4101#issuecomment-8027376027):
  `quasiFinite_of_etale`, `locallyQuasiFinite_of_etale`, `strictMono_of_locallyQuasiFinite`,
  `coheight_eq_of_generalizingMap`, `coheight_eq_of_flat_of_locallyQuasiFinite`,
  `coheight_eq_of_etale`, `ringKrullDim_stalk_eq_of_etale`,
  `mem_compl_iUnion_closure_of_coheight`, `preimage_compl_iUnion_closure` and
  `etale_height_shrink`, and the `k[t₀, t₁, …]` example above.
* Adapted from [Yonoha's topological receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4101#issuecomment-8029854267):
  `exists_lt_of_generalizingMap`, and the discrete-fibre argument in
  `strictMono_of_locallyQuasiFinite`.
* `notMem_closure_of_coheight` follows step 4 of the proof route in the body of Hub #4101, using
  `Order.coheight_add_one_le`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Set Topology

universe u v

namespace HigherToposTheory.NisnevichEtalePointHeight

/-- An étale ring map is quasi-finite, each for its own `RingHom.toAlgebra`. -/
theorem quasiFinite_of_etale {R S : Type*} [CommRing R] [CommRing S] {g : R →+* S}
    (hg : g.Etale) : g.QuasiFinite := by
  algebraize [g]
  change Algebra.QuasiFinite R S
  infer_instance

/-- An étale morphism of schemes is locally quasi-finite. This is a lemma, not an instance. -/
theorem locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f :=
  ⟨fun hU _ hV e ↦ quasiFinite_of_etale (f.etale_appLE hU hV e)⟩

/-- A locally quasi-finite morphism is strictly monotone for the specialization order. It need
not be injective. -/
theorem strictMono_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] :
    StrictMono (f : X → Y) := by
  intro a b hab
  have hba : b ⤳ a := Scheme.le_iff_specializes.mp hab.le
  have hle : f a ≤ f b := Scheme.le_iff_specializes.mpr (hba.map f.continuous)
  refine lt_of_le_not_ge hle fun hge ↦ hab.not_ge ?_
  have he : f b = f a :=
    ((Scheme.le_iff_specializes.mp hge).antisymm (hba.map f.continuous)).eq.symm
  obtain ⟨U, hU, hUi⟩ := isOpen_inter_eq_singleton_of_mem_discrete
    (f.isDiscrete_preimage_singleton (f a)) (show a ∈ f ⁻¹' {f a} from rfl)
  have haU : a ∈ U := (hUi.symm ▸ mem_singleton a : a ∈ U ∩ f ⁻¹' {f a}).1
  have hb : b ∈ U ∩ f ⁻¹' {f a} := ⟨hba.mem_open hU haU, he⟩
  rw [hUi, mem_singleton_iff] at hb
  exact hb ▸ le_rfl

/-- Along a generalizing map, a strict generalization of the image lifts to a strict
generalization. -/
theorem exists_lt_of_generalizingMap {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap f)
    (a : X) (b : Y) (h : f a < b) : ∃ a' : X, a < a' ∧ f a' = b := by
  obtain ⟨a', ha', rfl⟩ := hf (Scheme.le_iff_specializes.mp h.le)
  refine ⟨a', lt_of_le_not_ge (Scheme.le_iff_specializes.mpr ha') fun hge ↦ h.not_ge ?_, rfl⟩
  exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hge).map f.continuous)

/-- A generalizing, locally quasi-finite morphism preserves coheight. -/
theorem coheight_eq_of_generalizingMap {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    (hf : GeneralizingMap f) (x : X) : Order.coheight x = Order.coheight (f x) :=
  Order.coheight_eq_of_strictMono _ (strictMono_of_locallyQuasiFinite f)
    (exists_lt_of_generalizingMap f hf) x

/-- A flat, locally quasi-finite morphism preserves coheight. -/
theorem coheight_eq_of_flat_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [LocallyQuasiFinite f] (x : X) : Order.coheight x = Order.coheight (f x) :=
  coheight_eq_of_generalizingMap f (Flat.generalizingMap f) x

/-- An étale morphism preserves coheight, possibly infinite. -/
theorem coheight_eq_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    Order.coheight x = Order.coheight (f x) :=
  have := locallyQuasiFinite_of_etale f
  coheight_eq_of_flat_of_locallyQuasiFinite f x

/-- A flat, locally quasi-finite morphism preserves the Krull dimension of the stalks. -/
theorem ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [LocallyQuasiFinite f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
    coheight_eq_of_flat_of_locallyQuasiFinite f x]

/-- **DAG XI, Notation 2.14.** An étale morphism preserves the Krull dimension of the local
ring at every point. -/
theorem ringKrullDim_stalk_eq_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, coheight_eq_of_etale f x]

/-- Along a flat, quasi-finite ring map, a prime and its contraction have the same height. -/
theorem height_eq_height_comap_of_flat_of_quasiFinite {R S : CommRingCat.{u}} (g : R ⟶ S)
    (hflat : g.hom.Flat) (hqf : g.hom.QuasiFinite) (Q : Spec S) :
    Q.asIdeal.height = (Q.asIdeal.comap g.hom).height := by
  have : Flat (Spec.map g) := HasRingHomProperty.Spec_iff.mpr hflat
  have : LocallyQuasiFinite (Spec.map g) := HasRingHomProperty.Spec_iff.mpr hqf
  exact (idealHeight_eq_coheight S Q).trans
    ((coheight_eq_of_flat_of_locallyQuasiFinite (Spec.map g) Q).trans
      (idealHeight_eq_coheight R _).symm)

/-- Along an étale ring map, a prime and its contraction have the same height. -/
theorem height_eq_height_comap_of_etale {R S : CommRingCat.{u}} (g : R ⟶ S) (hg : g.hom.Etale)
    (Q : Spec S) : Q.asIdeal.height = (Q.asIdeal.comap g.hom).height := by
  have : Etale (Spec.map g) := HasRingHomProperty.Spec_iff.mpr hg
  exact (idealHeight_eq_coheight S Q).trans
    ((coheight_eq_of_etale (Spec.map g) Q).trans (idealHeight_eq_coheight R _).symm)

/-- A point of finite height `n` is not a specialization of a different point of height at
least `n`. The other point may have infinite height. -/
theorem notMem_closure_of_coheight {X : Scheme.{u}} {x y : X} {n : ℕ}
    (hx : Order.coheight x = n) (hy : (n : ℕ∞) ≤ Order.coheight y) (hne : y ≠ x) :
    x ∉ closure ({y} : Set X) := by
  intro h
  have hxy : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  have hlt : x < y := lt_of_le_not_ge hxy fun hyx ↦
    hne ((Scheme.le_iff_specializes.mp hxy).antisymm (Scheme.le_iff_specializes.mp hyx)).eq
  have h1 := (Order.coheight_add_one_le hlt).trans_eq hx
  have h2 := (show (n : ℕ∞) + 1 ≤ Order.coheight y + 1 by gcongr).trans h1
  exact absurd h2 (by norm_cast; omega)

/-- **Finite-height deletion.** If `x` has finite height `n` and finitely many points `yᵢ ≠ x`
have height at least `n`, then `x` lies in the open complement of `⋃ᵢ closure {yᵢ}`. -/
theorem mem_compl_iUnion_closure_of_coheight {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (y : ι → X) {x : X} {n : ℕ} (hx : Order.coheight x = n)
    (hy : ∀ i, (n : ℕ∞) ≤ Order.coheight (y i)) (hne : ∀ i, y i ≠ x) :
    IsOpen (⋃ i, closure ({y i} : Set X))ᶜ ∧ x ∈ (⋃ i, closure ({y i} : Set X))ᶜ := by
  refine ⟨(isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).isOpen_compl, ?_⟩
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  exact fun i ↦ notMem_closure_of_coheight hx (hy i) (hne i)

/-- Along an open immersion `j : U ⟶ X'`, the preimage of the complement of the closures of the
images of `yᵢ` is the complement of the closures of `yᵢ` in `U`. -/
theorem preimage_compl_iUnion_closure {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {ι : Type v} (y : ι → U) :
    j ⁻¹' (⋃ i, closure ({j (y i)} : Set X))ᶜ = (⋃ i, closure ({y i} : Set U))ᶜ := by
  have hw (i : ι) : j ⁻¹' closure ({j (y i)} : Set X) = closure ({y i} : Set U) := by
    simpa only [image_singleton] using
      (j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image {y i}).symm
  simp only [preimage_compl, preimage_iUnion, hw]

/-- **Deletion after an étale neighbourhood** (DAG XI, Lemma 2.20). Let `p : X' ⟶ X` be étale
and let `x'` lie over a point of finite height `n`. Let `U ⊆ X'` be open via `j` and let
`yᵢ ∈ U` be finitely many points of height at least `n` whose images differ from `x'`. Then
deleting the closures of the `j yᵢ` from `X'` leaves an open containing `x'`. Its preimage in `U`
is the complement of the closures of the `yᵢ` in `U`. -/
theorem etale_height_shrink {U X' X : Scheme.{u}} (j : U ⟶ X') [IsOpenImmersion j]
    (p : X' ⟶ X) [Etale p] (x' : X') {n : ℕ} (hx : Order.coheight (p x') = n)
    {ι : Type v} [Finite ι] (y : ι → U) (hy : ∀ i, (n : ℕ∞) ≤ Order.coheight (y i))
    (hne : ∀ i, j (y i) ≠ x') :
    IsOpen (⋃ i, closure ({j (y i)} : Set X'))ᶜ ∧
      x' ∈ (⋃ i, closure ({j (y i)} : Set X'))ᶜ ∧
      j ⁻¹' (⋃ i, closure ({j (y i)} : Set X'))ᶜ = (⋃ i, closure ({y i} : Set U))ᶜ := by
  have hy' (i : ι) : (n : ℕ∞) ≤ Order.coheight (j (y i)) :=
    (coheight_eq_of_isOpenImmersion j).symm ▸ hy i
  obtain ⟨ho, hm⟩ := mem_compl_iUnion_closure_of_coheight (fun i ↦ j (y i))
    ((coheight_eq_of_etale p x').trans hx) hy' hne
  exact ⟨ho, hm, preimage_compl_iUnion_closure j y⟩

end HigherToposTheory.NisnevichEtalePointHeight
